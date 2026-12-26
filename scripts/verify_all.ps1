#requires -Version 5.1
<#
.SYNOPSIS
    Full verification pipeline for Erdos128-Cert.
.DESCRIPTION
    1. Verifies the frozen TCB Spec.lean SHA-256 (LF-normalized bytes).
    2. Scans lean/Erdos128.lean, lean/Erdos128 (recursively), lean/AuditAxioms.lean,
       lean/AuditBound43.lean, and lean/AuditPilot43.lean (all 431 project Lean files)
       for forbidden tokens, after stripping Lean line and block comments.
    3. Builds the Erdos128 Lean library.
    4. Type-checks AuditAxioms.lean against the built library.
    5. With -FreshReplay, re-checks the compiled environment via
       `lake env leanchecker --fresh Erdos128`.
    6. With -IncludePythonChecks, runs the small-graph Python probe.
.PARAMETER FreshReplay
    Also run `lake env leanchecker --fresh Erdos128`.
.PARAMETER IncludePythonChecks
    Also run `python python/erdos128_tools/probe_sparse_half.py`.
#>
param(
    [switch]$FreshReplay,
    [switch]$IncludePythonChecks
)

$ErrorActionPreference = 'Stop'
$Root = Split-Path -Parent $PSScriptRoot
$ExpectedSha = 'fb550b5856c543d1618fce456d52a43cee533425956dd095f823b68715a486ca'
$SpecPath = Join-Path $Root 'lean/Erdos128/Spec.lean'
$ErdosDir = Join-Path $Root 'lean/Erdos128'
$AuditPath = Join-Path $Root 'lean/AuditAxioms.lean'
$LeanDir = Join-Path $Root 'lean'
$ProbePath = Join-Path $Root 'python/erdos128_tools/probe_sparse_half.py'

# Remove Lean comments while preserving line structure:
#   - line comments  : `-- ...` up to end of line
#   - block comments : `/- ... -/` (Lean block comments nest)
# String and char literals are respected so `--` inside them is not a comment.
function Remove-LeanComments {
    param([string]$Text)

    $sb = New-Object System.Text.StringBuilder ($Text.Length + 16)
    $i = 0
    $n = $Text.Length
    $blockDepth = 0
    $inString = $false

    while ($i -lt $n) {
        $c = $Text[$i]
        $next = [char]0
        if ($i + 1 -lt $n) { $next = $Text[$i + 1] }

        if ($blockDepth -gt 0) {
            if ($c -eq '/' -and $next -eq '-') {
                $blockDepth++
                [void]$sb.Append('  ')
                $i += 2
                continue
            }
            if ($c -eq '-' -and $next -eq '/') {
                $blockDepth--
                [void]$sb.Append('  ')
                $i += 2
                continue
            }
            if ($c -eq "`n" -or $c -eq "`r") {
                [void]$sb.Append($c)
            }
            else {
                [void]$sb.Append(' ')
            }
            $i++
            continue
        }

        if ($inString) {
            if ($c -eq '\' -and $i + 1 -lt $n) {
                [void]$sb.Append($c)
                [void]$sb.Append($next)
                $i += 2
                continue
            }
            if ($c -eq '"') { $inString = $false }
            [void]$sb.Append($c)
            $i++
            continue
        }

        if ($c -eq '"') {
            $inString = $true
            [void]$sb.Append($c)
            $i++
            continue
        }

        # Single closed character literal, e.g. 'a', '\n', '"'.
        if ($c -eq "'" -and $i + 2 -lt $n) {
            $probeLen = [Math]::Min(4, $n - $i)
            $m = [regex]::Match($Text.Substring($i, $probeLen), "^'(?:\\.|[^'\\])'")
            if ($m.Success) {
                [void]$sb.Append($m.Value)
                $i += $m.Length
                continue
            }
        }

        if ($c -eq '-' -and $next -eq '-') {
            # Line comment: blank it out but keep the terminating newline.
            [void]$sb.Append('  ')
            $i += 2
            while ($i -lt $n -and $Text[$i] -ne "`n" -and $Text[$i] -ne "`r") {
                [void]$sb.Append(' ')
                $i++
            }
            continue
        }

        if ($c -eq '/' -and $next -eq '-') {
            $blockDepth = 1
            [void]$sb.Append('  ')
            $i += 2
            continue
        }

        [void]$sb.Append($c)
        $i++
    }

    return $sb.ToString()
}

$TotalSteps = 4
if ($IncludePythonChecks) { $TotalSteps++ }

Write-Host "[1/$TotalSteps] Checking frozen Spec.lean SHA-256 (LF-normalized bytes)..."
if (-not (Test-Path -LiteralPath $SpecPath)) { throw "Missing $SpecPath" }
$RawBytes = [System.IO.File]::ReadAllBytes($SpecPath)
$LfBytes = [System.Collections.Generic.List[byte]]::new($RawBytes.Length)
for ($i = 0; $i -lt $RawBytes.Length; $i++) {
    $b = $RawBytes[$i]
    if ($b -eq 13 -and $i + 1 -lt $RawBytes.Length -and $RawBytes[$i + 1] -eq 10) {
        # Drop CR of a CRLF pair; LF is kept.
        continue
    }
    $LfBytes.Add($b)
}
$Sha = [System.Security.Cryptography.SHA256]::Create()
try {
    $HashBytes = $Sha.ComputeHash($LfBytes.ToArray())
}
finally {
    $Sha.Dispose()
}
$ActualSha = ([System.BitConverter]::ToString($HashBytes)).Replace('-', '').ToLowerInvariant()
if ($ActualSha -ne $ExpectedSha) {
    throw "Spec.lean SHA-256 mismatch: got $ActualSha, expected $ExpectedSha"
}
Write-Host "      OK ($ActualSha)"

Write-Host "[2/$TotalSteps] Scanning all project Lean files (Erdos128.lean, Erdos128/**, Audit*.lean) for forbidden tokens..."
if (-not (Test-Path -LiteralPath $ErdosDir)) { throw "Missing $ErdosDir" }
if (-not (Test-Path -LiteralPath $AuditPath)) { throw "Missing $AuditPath" }

$ScanFiles = @()
$ScanFiles += Get-Item -LiteralPath (Join-Path $LeanDir 'Erdos128.lean')
$ScanFiles += Get-ChildItem -LiteralPath $ErdosDir -Recurse -File -Filter '*.lean'
$ScanFiles += Get-Item -LiteralPath $AuditPath
foreach ($ExtraAudit in @('AuditBound43.lean', 'AuditPilot43.lean')) {
    $ExtraPath = Join-Path $LeanDir $ExtraAudit
    if (Test-Path -LiteralPath $ExtraPath) {
        $ScanFiles += Get-Item -LiteralPath $ExtraPath
    }
}

$ForbiddenPattern = '\b(sorry|admit|native_decide|axiom|implemented_by|extern|unsafe)\b|\bLean\.ofReduceBool\b'
$CandidatePattern = $ForbiddenPattern.Replace('\b', '')
$Hits = @()
foreach ($File in $ScanFiles) {
    $Text = [System.IO.File]::ReadAllText($File.FullName)
    # Comment removal only replaces characters with whitespace. Avoid
    # walking megabytes of numeric literals when there is no candidate.
    if (-not [regex]::IsMatch($Text, $CandidatePattern)) { continue }
    $Clean = Remove-LeanComments -Text $Text
    $Lines = $Clean -split "`r?`n"
    for ($Ln = 0; $Ln -lt $Lines.Length; $Ln++) {
        $TokenMatches = [regex]::Matches($Lines[$Ln], $ForbiddenPattern)
        foreach ($M in $TokenMatches) {
            $Hits += "$($File.FullName):$($Ln + 1): forbidden token '$($M.Value)'"
        }
    }
}
if ($Hits.Count -gt 0) {
    $Hits | ForEach-Object { Write-Host "      $_" }
    throw "Forbidden token(s) found in the Lean sources"
}
Write-Host "      OK ($($ScanFiles.Count) file(s) scanned, none found)"

Push-Location $LeanDir
try {
    Write-Host "[3/$TotalSteps] Building Erdos128 (lake build Erdos128)..."
    & lake build Erdos128
    if ($LASTEXITCODE -ne 0) { throw "lake build Erdos128 failed (exit $LASTEXITCODE)" }

    Write-Host "[4/$TotalSteps] Type-checking AuditAxioms.lean..."
    & lake env lean AuditAxioms.lean
    if ($LASTEXITCODE -ne 0) { throw "AuditAxioms.lean failed (exit $LASTEXITCODE)" }

    if ($FreshReplay) {
        Write-Host '[+] Fresh replay: lake env leanchecker --fresh Erdos128...'
        & lake env leanchecker --fresh Erdos128
        if ($LASTEXITCODE -ne 0) { throw "leanchecker --fresh failed (exit $LASTEXITCODE)" }
    }
}
finally {
    Pop-Location
}

if ($IncludePythonChecks) {
    Write-Host "[5/$TotalSteps] Running Python witness probe (probe_sparse_half.py)..."
    if (-not (Test-Path -LiteralPath $ProbePath)) { throw "Missing $ProbePath" }
    Push-Location $Root
    try {
        & python 'python/erdos128_tools/probe_sparse_half.py'
        if ($LASTEXITCODE -ne 0) { throw "probe_sparse_half.py failed (exit $LASTEXITCODE)" }
    }
    finally {
        Pop-Location
    }
}

Write-Host 'ALL CHECKS PASSED.'
