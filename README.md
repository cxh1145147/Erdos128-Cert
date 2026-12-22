# Erdos128-Cert

A Lean 4 formalization and verification project for **Erdős Problem #128** (the Sparse Half Conjecture, with prize).

## Overview

The frozen Trusted Computing Base is `lean/Erdos128/Spec.lean`, strictly aligned with the official statement in `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/128.lean`):

- `Erdos128.Erdos128Conjecture`: any graph `G` on `n` vertices in which every induced subgraph on at least `⌊n/2⌋` vertices has strictly more than `n^2/50` edges must contain a triangle.
- `Erdos128.SparseHalfBound`: contrapositive sparse-half formulation with a rational threshold `num/den`.
- `Erdos128.Erdos128RationalBound`, `Erdos128.Erdos128At`, and the balanced blow-up witness `Erdos128.blowupC5`.

`Spec.lean` is frozen; its LF-normalized SHA-256 is `fb550b5856c543d1618fce456d52a43cee533425956dd095f823b68715a486ca` and must not be edited.

## Benchmark Landscape (December 2026)

Constants are thresholds `c` in the sparse-half bound `e(G[S]) ≤ c·n²`; lower is stronger. The conjecture constant is `1/50 = 0.02`.

| Result | Constant | Proof status |
|---|---:|---|
| EFRS (1994) | `1/16 = 0.0625` | Classical benchmark |
| Keevash–Sudakov (2006) | `1/50` for `\|E\| ≤ n²/12` or `\|E\| ≥ n²/5` | Exact `1/50` in low/high edge-density regimes |
| Razborov ([arXiv:2104.09406](https://arxiv.org/abs/2104.09406)) | `27/1024 ≈ 0.026367` | Published flag-algebra bound |
| Wiseman / Palomar ([`PALOMAR-2026-12-04-000057`](https://delphi.science/r/palomar/PALOMAR-2026-12-04-000057)) | `1/39 ≈ 0.025641` | All-`n` Lean 4, kernel-checked |
| Sonny ([`gcy-erdos128-phase3-v1-rc10`](https://gocheckyourself.org/work/gcy-erdos128-phase3-v1-rc10/)) | `0.0253` | Public Lean claim |
| Eriksson ([`ARR-2026-29E9M584AC9CT82C`](https://airr.science/papers/ARR-2026-29E9M584AC9CT82C/)) | `0.0248` | Exact certificate + partial Lean |
| Garman (Dec 2026) | `241/10000 = 0.0241` | Non-Lean preprint |
| Núñez Gallego-Albertos ([`Jotanune/erdos-128-formalization`](https://github.com/Jotanune/erdos-128-formalization)) | `0.0230` | Lean with `Lean.ofReduceBool`, not TCB-0 |
| Erdős conjecture | `1/50 = 0.02` | Open |

### Erdos128-Cert Target Milestones

1. **Phase 1 — reusable exact foundation**: exact `1/50` low-density result covering `e(G) ≤ 0.092·n²` (`23/250`), plus double tightness for balanced `C5` and Petersen blow-ups.
2. **Phase 2/3 — TCB-0 pure-kernel record**: `1/42` (below Garman's `0.0241`), then `23/1000` (pure-kernel rebuild of `0.0230`), then `1/44` world record.
3. **Final — `1/50` stability program**: structural decomposition near `C5` and Petersen with a quantitative gap/stable certificate handling the remaining density regime.

## Multi-Agent Division

- **GPT-6.3-Astra (xhigh)**: strategy, proof architecture, and reduction lemmas.
- **Gemini Neon**: independent review of the TCB and final audit.
- **DeepSeek (via Claude Code)**: Lean implementation, tooling, and computational probes.

## Verification

The all-`n` bound at `1/42` is exported as `Erdos128.erdos_128_constant_42` in
[`Bound42.lean`](lean/Erdos128/Bound42.lean). The eight middle-density certificates
are checked in Lean. See the [Phase 3.3 report](docs/phase3_bound42_report.md)
for the proof structure, timings and audit. The conjectured threshold remains `1/50`.

```powershell
pwsh -File scripts/verify_all.ps1                         # LF SHA-256, comment-stripped forbidden-token scan, lake build, AuditAxioms
pwsh -File scripts/verify_all.ps1 -FreshReplay            # additionally runs lake env leanchecker --fresh Erdos128
pwsh -File scripts/verify_all.ps1 -IncludePythonChecks    # additionally runs python/erdos128_tools/probe_sparse_half.py
python -B -m python.erdos128_sdp.export_lean --slices all --check  # compare all generated Lean files byte for byte
```

The forbidden-token scan covers `lean/Erdos128.lean`, all Lean sources under
`lean/Erdos128/` and `lean/AuditAxioms.lean`. It ignores line and nested block
comments. The audit checks the axiom dependencies of every theorem in the
imported project modules, including private and generated declarations.
