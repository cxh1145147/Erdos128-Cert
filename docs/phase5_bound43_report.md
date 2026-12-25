# Phase 5 Final Report · Pure-Kernel Lean 4 Proof of `1/43`

**`Erdos128.bound_43 : SparseHalfBound 1 43` and `Erdos128.erdos_128_constant_43 : Erdos128RationalBound 1 43` are fully built, axiom-audited across all 444 `Erdos128` modules, and replayed module-by-module via Lean 4.35.0's standalone `leanchecker` on Linux (WSL2).**

All 39 closed density bands covering `[221/1000, 377/1000]` combine with the existing pure-kernel outer reductions (`low_density_43` in [LowDensity.lean](../lean/Erdos128/LowDensity.lean), `high_density_43` and `reduction_43` in [HighDensityIndep.lean](../lean/Erdos128/HighDensityIndep.lean), consumed by [Middle.lean](../lean/Erdos128/Middle.lean)) to prove unconditionally for every finite triangle-free simple graph $G$ on $n \ge 0$ vertices that there exists $S \subseteq V$ with $2|S| + 1 \ge n$ and $43\,e(G[S]) \le n^2$. Earlier bounds [`Bound5_211.lean`](../lean/Erdos128/Bound5_211.lean) and [`Bound42.lean`](../lean/Erdos128/Bound42.lean) are preserved via one-line monotonicity (`bound_43 → bound_5_211 → bound_42`).

Supporting archived verification artifacts in `docs/`:
- [`docs/bound43_audit_axioms.txt`](bound43_audit_axioms.txt): complete verbatim `AuditAxioms.lean` output (`222,421` declarations / `207,136` theorems across `444` `Erdos128` modules).
- [`docs/bound43_source_manifest.sha256`](bound43_source_manifest.sha256): LF-normalized SHA-256 digests and line counts for all `448` tracked Lean 4 source files.

## Hybrid 3-Tier Certificate Footprint

The 39 slices in [cover43/](../python/erdos128_sdp/evidence/cover43/) cover `[0.221, 0.377]` with 38 exact shared endpoints and uniform certified Python upper bound $10987418263505010119701 / 472459072839277547520000 \le 0.023255809647 < 1/43$ (weakest slice `[291, 293]`, margin $4.30743 \times 10^{-9}$):

| Tier | Density ranges (×1000) | Slices | Host columns | Factors | Scalar rows | Max cleared bits (even/odd/scalar) |
|---|---|---:|---:|---:|---:|---|
| `order8` | `[221, 265]`, `[349, 377]` | 13 | 5,330 | 3,230 | 1,565 | 38 / — / 65 |
| `order9_r7` | `[265, 272]`, `[328, 349]` | 8 | 15,176 | 2,490 | 12,281 | 39 / 42 / 69 |
| `order9_odd` | `[272, 328]` | 18 | 34,146 | 8,340 | 43,750 | 40 / 44 / 76 |
| **Total** | **`[221, 377]`** | **39** | **54,652** | **14,060** | **57,596** | **40 / 44 / 76** |

### Disjoint Lean File Inventory (448 `.lean` files total)

| Disjoint category | Files | Notes |
|---|---:|---|
| Hand-written core, entry, audit, `Cert/`, and `Cert9/` files (excluding generated `Bound43.lean`, `AuditBound43.lean`) | 43 | 6,848 lines (adding generated `Bound43.lean` + `AuditBound43.lean` gives the 45-file / 7,099-line appendix tables) |
| Deterministic generated files from `export_lean9.py --all` | 395 | 656,873,992 bytes (392 under `Cert9/` + `Bound43.lean` + `AuditBound43.lean` + `Pilot43.lean`) |
| Legacy generated order-8 shared files under `Cert/` | 9 | `Reps.lean`, `Layout.lean`, `Tables.lean`, `Orbits0.lean`–`Orbits5.lean` |
| Pilot audit script | 1 | `AuditPilot43.lean` |
| **Total** | **448** | **444** imported in `Erdos128` closure (umbrella `Erdos128.lean` + **443** non-umbrella modules: **438** declaration-introducing + **5** import aggregators `Cert.Shared`, `Cert9.Shared1/3/5/7`) |

Compiled `.olean` disk usage measured in WSL2 via `du -sh`: `703M` under `.lake/build/lib/lean/Erdos128/Cert9` (total `846M` under `.lake/build/lib/lean/Erdos128` prior to pruning cached old `5/211` `.olean`s).

## Linux (WSL2) and Python Verification Measurements

Measured on Linux under WSL2 `Ubuntu-26.04` (`Linux 6.18.58`, `x86_64-unknown-linux-gnu`, 12 CPUs, 15 GiB RAM, Lean `v4.35.0` `eb6cafb`, Mathlib `v4.35.0` cache) and Windows Python `3.14.7` (NumPy `2.5.4`, SciPy `1.18.1`, solver-free):

| Verification Command | Wall Time | Peak RSS (`/usr/bin/time -v`) | Outcome |
|---|---:|---:|---|
| `taskset -c 0-5 env LEAN_NUM_THREADS=6 lake build Erdos128.Bound43` (after shared orbit warmup) | `44m 44.60s` (`15,665.8s` user, 592% CPU) | **2.47 GiB** (`2,587,828 KiB`) | Exit 0, 1,748 jobs |
| `lake build Erdos128` (wired top-level assembly, incremental) | `5.36s` | **0.90 GiB** (`939,332 KiB`) | Exit 0, 1,754 jobs |
| `lake env lean AuditAxioms.lean` | `5.14s` | **2.62 GiB** (`2,746,740 KiB`) | **222,421 declarations (207,136 theorems) across 444 `Erdos128` modules**, contained in `[propext, Classical.choice, Quot.sound]`, 4 negative controls passed |
| 6-core per-module standalone `leanchecker <Mod>` across all **439** `Bound43` closure modules (`scripts/replay_bound43_parallel.py`) | `69.54 min` (`4,172.29s`, `394.09 min` sum time, 5.67× utilization) | **2.96 GiB** (`3,106,204 KiB` on `Erdos128.Cert.Tables`; `3,006 MiB` on `Cert9.Autos7`) | **439 / 439 passed** (exit 0) |
| Standalone `leanchecker <Mod>` on remaining **4** non-umbrella modules (`Tightness`, `Bound5_211`, `Bound42`, `Cert.Orbits`) | `< 15s` | `< 2.6 GiB` | **4 / 4 passed** (all **443 / 443** non-umbrella modules in `Erdos128` passed; `Erdos128.lean` has 0 declarations) |
| `python -B -m python.erdos128_sdp.export_lean9 --all --check` | `196s` | — | 54,652 strict inequalities; 395 files (656,873,992 bytes) byte-identical |
| `python -B -m python.erdos128_sdp.route_b_cover43_replay` | `62s` | — | 39 / 39 closed slices (`[221, 377]`), zero gaps, uniform bound `< 1/43` |
| `python -B -m unittest python.erdos128_sdp.test_sdp python.erdos128_sdp.test_root5 python.erdos128_sdp.test_cover43` | `60.1s` | — | **17 / 17** tests passed (6 + 3 + 8) |
| Frozen `Spec.lean` LF SHA-256 & comment-stripped forbidden-token scan (448 `.lean` files, 8 tokens) | `11s` | — | `fb550b5856c543d1618fce456d52a43cee533425956dd095f823b68715a486ca`, **0 hits** |

### Replay Trust Boundary and Monolithic `--fresh` Note

We replayed every non-umbrella module of the 444-module `Erdos128` import closure using Lean `v4.35.0`'s standalone `leanchecker` (`leanchecker <Mod>`), which uses Lean's own kernel implementation to check each module's replayable declarations against its imported `.olean` environment. Covering the complete project closure against a consistent build gives compositional replay of all project declarations, conditional on imported external dependency `.olean`s (Lean core / Mathlib) and the Lean implementation. We did **not** complete a monolithic empty-environment `leanchecker --fresh Erdos128` replay of the full 39-slice library; full monolithic fresh-replay time and peak memory remain unmeasured (the 439-module per-module summed time of `394.09 min` indicates a several-hour single-core workload, and compliance with a 7.7 GB monolithic `--fresh` runner budget has not been established). Separately, the two-slice pilot `Erdos128.Pilot43` (`[265, 270]` and `[291, 293]`) passed monolithic `leanchecker --fresh` on Windows in `1h 28m 29s` (`2.585 GB` decimal peak working set).

## Top 10 Slowest Modules in Per-Module Standalone `leanchecker`

| Module | Time (s) | Peak RSS (MiB) |
|---|---:|---:|
| `Erdos128.Cert9.Lanes7` | 453.3 | 2,551 |
| `Erdos128.Cert9.Autos7` | 412.3 | 3,006 |
| `Erdos128.Cert9.Checks297` | 336.2 | 1,913 |
| `Erdos128.Cert9.Checks301` | 335.2 | 1,897 |
| `Erdos128.Cert9.Checks299` | 334.7 | 1,912 |
| `Erdos128.Cert9.Checks307` | 334.5 | 1,902 |
| `Erdos128.Cert9.Checks295` | 332.8 | 1,899 |
| `Erdos128.Cert9.Checks304` | 332.6 | 1,913 |
| `Erdos128.Cert9.Checks312` | 329.9 | 1,912 |
| `Erdos128.Cert9.Checks315` | 329.9 | 1,911 |
