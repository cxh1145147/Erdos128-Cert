# Erdos128-Cert

A Lean 4 formalization and verification project for **Erdős Problem #128** (the Sparse Half Conjecture, with prize).

## Overview

The frozen Trusted Computing Base is `lean/Erdos128/Spec.lean`, strictly aligned with the official statement in `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/128.lean`):

- `Erdos128.Erdos128Conjecture`: any graph `G` on `n` vertices in which every induced subgraph on at least `⌊n/2⌋` vertices has strictly more than `n^2/50` edges must contain a triangle.
- `Erdos128.SparseHalfBound`: contrapositive sparse-half formulation with a rational threshold `num/den`.
- `Erdos128.Erdos128RationalBound`, `Erdos128.Erdos128At`, and the balanced blow-up witness `Erdos128.blowupC5`.

`Spec.lean` is frozen; its LF-normalized SHA-256 is `fb550b5856c543d1618fce456d52a43cee533425956dd095f823b68715a486ca` and must not be edited.

## Benchmark Landscape (December 2026)

Constants are thresholds `c` in the sparse-half bound `e(G[S]) ≤ c·n²`; lower is stronger. The conjectured constant is `1/50 = 0.02`.

| Result | Constant | Proof / verification status |
|---|---:|---|
| Random half (trivial) | `1/16 = 0.0625` | Elementary expectation |
| EFRS (1994) | `1/30 ≈ 0.033333` | Published classical bound |
| Krivelevich (1995) | `1/36 ≈ 0.027778` | Published classical bound |
| Keevash–Sudakov (2006) | `1/50` for `\|E\| ≤ n²/12` or `\|E\| ≥ n²/5` | Published exact `1/50` in low/high regimes |
| Norin–Yepremyan (2015) | `1/50` for `d̄ ≥ (2/5-ε)n`, `δ ≥ 5n/14`, or near Petersen | Published exact `1/50` in dense/structured regimes |
| Razborov ([arXiv:2104.09406](https://arxiv.org/abs/2104.09406)) | `27/1024 ≈ 0.026367` (and `1/50` for `\|E\| ≤ (33-√161)n²/232 ≈ 0.0875n²`) | Published flag-algebra bound |
| Chris Wiseman / Palomar ([`PALOMAR-2026-12-04-000057`](https://delphi.science/r/palomar/PALOMAR-2026-12-04-000057)) | `1/39 ≈ 0.025641` | Reported all-`n` Lean 4, kernel-checked |
| Sonny ([`gcy-erdos128-phase3-v1-rc10`](https://gocheckyourself.org/reports/gcy-erdos128-phase3-v1-rc10/)) | `0.0253` | Reported public Lean archive |
| Lluis Eriksson ([`ARR-2026-29E9M584AC9CT82C`](https://airr.science/papers/ARR-2026-29E9M584AC9CT82C/)) | `31/1250 = 0.0248` | Reported exact certificate + partial Lean |
| Javier Núñez Gallego-Albertos ([`Jotanune/erdos-128-formalization` v2.0.0](https://github.com/Jotanune/erdos-128-formalization/releases/tag/v2.0.0)) | `< 23/1000 = 0.0230` (nonempty graphs; low density `7751/80000 = 0.0968875`) | Reported Lean 4 with `Lean.ofReduceBool` (not pure-kernel) |
| **`Erdos128-Cert` (this repository)** | **`5/211 ≈ 0.02369668`** (and exact `1/50` for `\|E\| ≤ 0.092n²` or `\|E\| ≥ 0.1999n²`) | **All-`n` Lean 4, pure-kernel (`[propext, Classical.choice, Quot.sound]` only)** |
| Erdős conjecture | `1/50 = 0.02` | Open for `0.092n² < \|E\| < 0.1999n²` |

## Project Status

- **Completed (Lean 4 pure-kernel verified):**
  - Unconditional all-`n` sparse-half bound `5/211` (`Erdos128.erdos_128_constant_5_211`, `Erdos128.bound_5_211`). Fourteen closed order-8 slices cover ordered edge densities in `[0.221, 0.377]`. The outer regimes use the existing `1/43` reductions.
  - Unconditional all-`n` two-sided exact `1/50` density regimes (`Erdos128.exact_density_regimes`: `e(G) ≤ 23/250 · n² = 0.092·n²` via `low_density_exact_50` and `e(G) ≥ 1999/10000 · n² = 0.1999·n²` via `high_density_exact_50`).
  - Double exact `1/50` sharpness for balanced `C5` blow-ups (`blowupC5_exact`, `blowupC5_tight`) and balanced Petersen blow-ups (`blowupPetersen_exact`, `blowupPetersen_tight`), plus constant necessity (`sparseHalf_constant_necessary`).
- **Exploratory Python evidence (not formalized in Lean):**
  - `python/erdos128_sdp/evidence/round2/obstruction43.json.gz`: rational primal feasibility witness for the fixed `[0.30, 0.31]` order-8 relaxation with the 48 raw blocks and 1,747 archived split inequalities at threshold `1/43`.
- **Open research directions:** pure-kernel `1/43`, `23/1000`, `1/44`, and the full `1/50` stability program around `C5` and Petersen blow-ups.

## AI-Assisted Workflow Disclosure

This repository was developed under author direction (`Cui Xinghui`) using a multi-model workflow:

- **GPT-6.3-Astra (Codex CLI):** mathematical strategy, SDP certificate search, and the Lean 4 proof modules.
- **Gemini Neon (Antigravity):** frozen TCB specification design, independent mathematical/kernel audit, adversarial review, and manuscript drafting.
- **DeepSeek (`deepseek-v4.1-flash-1214`, Claude Code CLI):** verification harness scaffolding (`scripts/verify_all.ps1`) and exploratory witness probes (`python/erdos128_tools/probe_sparse_half.py`).

## Verification

[`Bound5_211.lean`](lean/Erdos128/Bound5_211.lean) assembles the 5,740 kernel-checked
columns. [`Bound42.lean`](lean/Erdos128/Bound42.lean) derives the earlier `1/42`
exports by monotonicity. The [Route B verification report](docs/phase4_bound5_211_report.md)
records the proof structure, timings, memory use and audit. The conjectured threshold remains `1/50`.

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
