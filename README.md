# Erdos128-Cert

A pure-kernel Lean 4 formalization and verification project for **Erdős Problem #128** (the Sparse Half Conjecture, \$250 prize).

## Overview

The frozen mathematical specification is `lean/Erdos128/Spec.lean`, aligned with the official statement in `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/128.lean`):

- `Erdos128.Erdos128Conjecture`: any graph `G` on `n` vertices in which every induced subgraph on at least `⌊n/2⌋` vertices has strictly more than `n^2/50` edges must contain a triangle.
- `Erdos128.SparseHalfBound`: contrapositive sparse-half formulation with a rational threshold `num/den`.
- `Erdos128.Erdos128RationalBound`, `Erdos128.Erdos128At`, and the balanced blow-up witness `Erdos128.blowupC5`.

`Spec.lean` is frozen; its LF-normalized SHA-256 is `fb550b5856c543d1618fce456d52a43cee533425956dd095f823b68715a486ca` and must not be edited.

## Benchmark Landscape (December 2026)

Constants are thresholds `c` in the sparse-half bound `e(G[S]) ≤ c·n²`; lower is stronger. The conjectured constant is `1/50 = 0.02`.

| Result | Constant | Proof / verification status |
|---|---:|---|
| Random half (trivial) | `1/16 = 0.0625` | Elementary expectation (via Mantel's theorem) |
| EFRS (1994) | `1/30 ≈ 0.033333` | Published classical bound |
| Krivelevich (1995) | `1/36 ≈ 0.027778` | Published classical bound |
| Keevash–Sudakov (2006) | `1/50` for `\|E\| ≤ n²/12` or `\|E\| ≥ n²/5` | Published exact `1/50` in low/high regimes (Theorem 1.1 for `≥ n²/5`, Proposition 1.2 for `≤ n²/12`) |
| Norin–Yepremyan (2015) | `1/50` for `δ ≥ 5n/14`, `e ≥ (1/5-γ)n²`, or near balanced Petersen blow-up | Published exact `1/50` in dense/structured regimes (Theorems 1.1, 1.2, 6.3) |
| Razborov ([arXiv:2104.09406](https://arxiv.org/abs/2104.09406)) | `27/1024 ≈ 0.026367` (and `1/50` for `\|E\| ≤ (33-√161)n²/232 ≈ 0.0875n²`) | Published flag-algebra bound |
| Chris Wiseman / Palomar ([`PALOMAR-2026-12-04-000057`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000057&version=1)) | `1/39 ≈ 0.025641` | Registered all-`n` Lean 4, kernel-checked (`erdos_128_constant_39` at commit `def2cb9d`; linked in `FormalConjectures` as `erdos_128.variants.constant_39`) |
| Sonny ([`gcy-erdos128-phase3-v1-rc10`](https://gocheckyourself.org/reports/gcy-erdos128-phase3-v1-rc10/), [DOI](https://doi.org/10.5281/zenodo.24990284)) | `0.0253` | Archived zero-Mathlib Lean 4 `410`-host discharge (Phase-4 Mathlib glue listed as open) |
| Lluis Eriksson ([`ARR-2026-29E9M584AC9CT82C`](https://airr.science/papers/ARR-2026-29E9M584AC9CT82C/), [DOI](https://doi.org/10.5281/zenodo.24827789)) | `31/1250 = 0.0248` (`n ≥ 1`) | Archived exact rational certificate + 23 standalone Lean lemmas |
| `Erdos128-Cert` v1 ([`certxiv:2612.00160v1`](https://certxiv.org/abs/certxiv:2612.00160v1)) | `1/42 ≈ 0.023810` | Published all-`n` Lean 4, `TCB-0` kernel-verified (order 8, 8 slices, commit `a4a426f`) |
| Javier Núñez Gallego-Albertos ([`Jotanune/erdos-128-formalization` v2.0.0](https://github.com/Jotanune/erdos-128-formalization/releases/tag/v2.0.0), [DOI](https://doi.org/10.5281/zenodo.25121164)) | `< 23/1000 = 0.0230` (`n > 0` strict / all-`n` weak; companion low density `7751/80000`) | Archived Lean 4 with `Lean.ofReduceBool` (for both global and low-density theorems) |
| **`Erdos128-Cert` (this repository)** | **`1/43 ≈ 0.02325581`** (and exact `1/50` for `\|E\| ≤ 0.092n²` or `\|E\| ≥ 0.1999n²`) | **All-`n` Lean 4, pure-kernel (`[propext, Classical.choice, Quot.sound]` only; order 8/9 hybrid, 39 slices)** |
| Erdős conjecture | `1/50 = 0.02` | `0.092n² < \|E\| < 0.1999n²` remains outside the exact `1/50` coverage established by this repository |

## Project Status

- **Completed (Lean 4 pure-kernel verified):**
  - Unconditional all-`n` sparse-half bound **`1/43`** (`Erdos128.erdos_128_constant_43`, `Erdos128.bound_43`, `Erdos128.middle_bound_43`). Thirty-nine closed slices cover ordered edge densities in `[0.221, 0.377]` via a 3-tier hybrid cover: 13 order-8 slices (`[0.221, 0.265]` and `[0.349, 0.377]`), 8 order-9 `r = 7` slices (`[0.265, 0.272]` and `[0.328, 0.349]`), and 18 order-9 full odd-root (`r = 1, 3, 5, 7`) slices (`[0.272, 0.328]`), certifying all **54,652** integer host columns strictly negative.
  - Monotonicity corollaries preserving earlier exports: `Erdos128.bound_5_211` / `Erdos128.erdos_128_constant_5_211` (`Bound5_211.lean`) and `Erdos128.bound_42` / `Erdos128.erdos_128_constant_42` (`Bound42.lean`).
  - Unconditional all-`n` two-sided exact `1/50` density regimes (`Erdos128.exact_density_regimes`: `e(G) ≤ 23/250 · n² = 0.092·n²` via `low_density_23_250` and `e(G) ≥ 1999/10000 · n² = 0.1999·n²` via `high_density_exact_50`).
  - Double exact `1/50` sharpness for even-scale balanced `C5` blow-ups (`blowupC5_tight`, with `blowupC5_exact` giving `k⌊k/2⌋` for all `k`) and balanced Petersen blow-ups (`blowupPetersen_exact`, `blowupPetersen_tight`), plus constant necessity (`sparseHalf_constant_necessary`).
- **Archived Python SDP enclosure & ablation evidence (not formalized in Lean):**
  - Certified outward-rounded rational enclosures for tested finite SDP relaxations at `ρ = 0.300`: order 8 (`[0.023582, 0.023587]`) and order 9 `r = 7`-only (`[0.023375, 0.023400]`), plus the frozen-relaxation `r = 3` omission control (`without3_point`, floor `0.02325615 > 1/43` within the frozen `fixedplus` projection, though rejected by unrestricted `r = 5` blocks and the archived split union) in `python/erdos128_sdp/evidence/route_b/` and `evidence/route_b_root5/`.
- **Open research directions:** pure-kernel `23/1000`, `1/44`, and the full `1/50` stability program around `C5` and Petersen blow-ups.

## AI-Assisted Workflow Disclosure

This repository was developed under author direction (`Cui Xinghui`) using a multi-model workflow:

- **GPT-6.3-Astra (Codex CLI):** mathematical strategy, order-8/order-9 SDP certificate search, subspace-projected PSD cones, adversarial manuscript review, and the Lean 4 proof & exporter modules.
- **Gemini Neon (Antigravity):** frozen specification design, independent mathematical/kernel audit, adversarial review, Linux verification orchestration, and manuscript drafting.
- **DeepSeek (`deepseek-v4.1-flash-1214`, Claude Code CLI):** verification harness scaffolding (`scripts/verify_all.ps1`) and exploratory witness probes (`python/erdos128_tools/probe_sparse_half.py`).

## Verification

The immutable **verification baseline** commit is `2f6ac31d9aac466d0ea6e108bb55b86f72d961a9` (zero `.lean` source diff from `523b083f6dbc0caeaa5a0cec83f89217d404435a` and zero `lean/` diff relative to the subsequent manuscript commit; complete 567-line zero-warning verbatim axiom audit in [`docs/bound43_audit_axioms.txt`](docs/bound43_audit_axioms.txt), 431-file LF SHA-256 manifest in [`docs/bound43_source_manifest.sha256`](docs/bound43_source_manifest.sha256), complete 426-module standalone `leanchecker` ledger in [`docs/replay_bound43.tsv`](docs/replay_bound43.tsv), and primary-source/versioned literature excerpts in [`docs/literature_sources.md`](docs/literature_sources.md)).

All **355/355** generated `Cert9/` numerical certificate modules (`383/426` non-umbrella modules in `Erdos128`) have **zero transitive `Mathlib` imports**. Six small data-only elaboration-time helpers (`Cert9/Emit*.lean`, 429 lines) reconstruct compact 48-bit factors, 5-bit cut patterns, 96-bit cache pages (`baseShift = 2^94`), and `W`-only orbit witnesses into ordinary `noncomputable` `Nat` literals and `Block`/`Block9` definitions (without synthesizing any proofs or axioms), shrinking the entire `lean/` tree to **`38.45 MiB`** (`75.04 MiB` / `78.69 MB` full checked-out repository) and compiled `Erdos128` `.olean`s to **`437M`**. Mathematical sufficiency is established entirely in the Lean 4 kernel by the `decide +kernel` predicates across all 54,652 host columns, while external source reproducibility (`export_lean9.py --all --check`) regenerates all 358 compact Lean source files byte-for-byte and independently replays the integer arithmetic in Python. All 39 slice bridges are assembled directly in [`Bound43.lean`](lean/Erdos128/Bound43.lean); [`Bound5_211.lean`](lean/Erdos128/Bound5_211.lean) and [`Bound42.lean`](lean/Erdos128/Bound42.lean) derive the earlier `5/211` and `1/42` exports by monotonicity (`bound_43 → bound_5_211 → bound_42`). See [docs/phase5_bound43_report.md](docs/phase5_bound43_report.md) for the full native Linux build (`29:18` on 10 cores), axiom audit (`141,288` declarations / `80,750` theorems across `427` `Erdos128` modules), 8-worker per-module standalone `leanchecker` replay (`426/426` passed in `42.32 min`, peak single-module RSS `2.43 GiB`), and multi-module `leanchecker Erdos128` RAM probes (`3.35 GB` at 2 threads, `5.54 GB` at 4 threads).

```bash
# 1. Linux / WSL2 build and axiom audit (Lean v4.35.0 + Mathlib cache)
cd lean
taskset -c 0-9 lake build Erdos128
lake env lean AuditAxioms.lean
cd ..

# 2. Parallel per-module standalone leanchecker replay across all 426 non-umbrella modules
python3 scripts/replay_bound43_parallel.py --workers 8 --log-file docs/replay_bound43.tsv

# 3. Smaller pilot & Zero-Mathlib check (from lean/)
lake build Erdos128.Pilot43 Erdos128.Cert9.O8Checks221
lake env lean AuditPilot43.lean
lake env leanchecker Erdos128.Cert9.Data291R7
lake env leanchecker Erdos128.Cert9.Checks291

# 4. Python solver-free certificate, exporter, and test-suite checks (from repo root; requires numpy and scipy)
python3 -B -m python.erdos128_sdp.route_b_cover43_replay
python3 -B -m python.erdos128_sdp.export_lean9 --all --check
python3 -B -m unittest python.erdos128_sdp.test_sdp python.erdos128_sdp.test_root5 python.erdos128_sdp.test_cover43
```

The staged [Linux build](scripts/build_bound43_linux.sh) checks the loaded module names of representative numerical imports and fails if any load Mathlib. On Windows, `scripts/verify_all.ps1` runs the frozen `Spec.lean` LF SHA-256 check, comment-stripped forbidden-token scan across all 431 project Lean files (8 forbidden tokens), `lake build Erdos128`, and `AuditAxioms.lean` (with optional `-FreshReplay` and `-IncludePythonChecks`).
