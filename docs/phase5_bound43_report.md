# Phase 5 Final Report · Pure-Kernel Lean 4 Proof of `1/43` (Sub-80 MB Elaborated Compression & Zero-Mathlib Decoupled)

**`Erdos128.bound_43 : SparseHalfBound 1 43` and `Erdos128.erdos_128_constant_43 : Erdos128RationalBound 1 43` are fully built, axiom-audited across all 427 `Erdos128` modules, and replayed module-by-module via Lean 4.35.0's standalone `leanchecker` on Linux (WSL2).**

All 39 closed density bands covering `[221/1000, 377/1000]` are assembled directly in [Bound43.lean](../lean/Erdos128/Bound43.lean) and combined with the pure-kernel outer reductions (`low_density_43` in [LowDensity.lean](../lean/Erdos128/LowDensity.lean), `high_density_43` and `reduction_43` in [HighDensityIndep.lean](../lean/Erdos128/HighDensityIndep.lean), consumed by [Middle.lean](../lean/Erdos128/Middle.lean)) to prove unconditionally for every finite triangle-free simple graph $G$ on $n \ge 0$ vertices that there exists $S \subseteq V$ with $2|S| + 1 \ge n$ and $43\,e(G[S]) \le n^2$. Earlier bounds [`Bound5_211.lean`](../lean/Erdos128/Bound5_211.lean) and [`Bound42.lean`](../lean/Erdos128/Bound42.lean) are preserved via one-line monotonicity (`bound_43 → bound_5_211 → bound_42`).

Supporting archived verification artifacts in `docs/`:
- [`docs/bound43_audit_axioms.txt`](bound43_audit_axioms.txt): complete verbatim `AuditAxioms.lean` output (`567` lines, zero dependency warnings; `141,288` declarations / `80,750` theorems across `427` `Erdos128` modules; all 9 pinned Lake dependencies verified at exact manifest revisions with zero non-whitespace diffs).
- [`docs/bound43_source_manifest.sha256`](bound43_source_manifest.sha256): LF-normalized SHA-256 digests for all `431` tracked Lean 4 source files.
- [`docs/replay_bound43.tsv`](replay_bound43.tsv): complete per-module standalone `leanchecker` replay ledger (`426/426` `PASS` rows with elapsed seconds and peak RSS KiB).

## Hybrid 3-Tier Certificate Footprint & Sub-80 MB Pure-Kernel Compression

The 39 slices in [cover43/](../python/erdos128_sdp/evidence/cover43/) cover `[0.221, 0.377]` with 38 exact shared endpoints and uniform certified Python upper bound $10987418263505010119701 / 472459072839277547520000 \le 0.023255809647 < 1/43$ (weakest slice `[291, 293]`, margin $4.30743 \times 10^{-9}$):

| Tier | Density ranges (×1000) | Slices | Host columns | Factors | Scalar rows | Max cleared bits (even/odd/scalar) |
|---|---|---:|---:|---:|---:|---|
| `order8` | `[221, 265]`, `[349, 377]` | 13 | 5,330 | 3,230 | 1,565 | 38 / — / 65 |
| `order9_r7` | `[265, 272]`, `[328, 349]` | 8 | 15,176 | 2,490 | 12,281 | 39 / 42 / 69 |
| `order9_odd` | `[272, 328]` | 18 | 34,146 | 8,340 | 43,750 | 40 / 44 / 76 |
| **Total** | **`[221, 377]`** | **39** | **54,652** | **14,060** | **57,596** | **40 / 44 / 76** |

Compared with the initial unoptimized 39-slice export (`b050d6d`, `656.87 MB` generated source, `846M` `.olean`s, `222,421` declarations), six pure-kernel engineering optimizations preserve the exact same 39 mathematical certificates while reducing `lean/` to **`38.45 MiB` (`40.32 MB`)** and the entire tracked repository (including all untouched Python evidence) to **`75.04 MiB` (`78.69 MB`)**:
1. **Root-7 feature quotient** (`export_lean9.py`): quotients identical `(factor, split_level)` flag coordinates via `Block9.index`.
2. **Bounded-size `noncomputable` lookup subtrees + known-mass scoring** (`Lookups`, `ScanChecks.lean`, `StreamChecks.lean`): eliminates dead compiler IR from `.olean`s and removes the redundant mass traversal in `score9`, speeding `Checks291` replay by **3.2×** (`~333s → 104.5s`).
3. **Grouped 16-host interval checks + folded slice bridges** (`Bound43.lean`): reduces `Checks*` `.olean` size from `~138 MiB` to **`7.0 MiB`** and folds all 39 tiny `Slice*`/`O8Slice*` wrappers into `Bound43.lean`, cutting theorems from `207,136 → 80,750` (`-61.0%`).
4. **7-basis-vector `Lanes7` check** (`Cert9/Basis.lean`): reduces root-7 lane checking from `967,552` to `52,913` basis evaluations, speeding `Lanes7` replay by **16.4×** (`453.3s → 27.6s`).
5. **Zero-Mathlib numerical layer decoupling**: splits numerical definitions and boolean checkers out of Mathlib soundness bridges so **355/355** generated `Cert9/` modules (`383/426` non-umbrella modules in `Erdos128`) have **zero transitive `Mathlib` imports**, cutting 2-vCPU 5-module concurrent `leanchecker` RAM by **5.0×** (`11.12 GiB → 2.24 GiB`).
6. **Data-only elaboration-time reconstruction & 96-bit caches** (`Cert9/EmitCore.lean`, `Emit8.lean`, `Emit9.lean`, `EmitCache.lean`, `EmitOrbit.lean`, `EmitLayout.lean`, `SharedIdx.lean`; `429` lines total): stores only compact 48-bit factors, 5-bit cut patterns, deduplicated block indices, and minimal `W`-only orbit witnesses in Git; six small data-only elaborators emit ordinary `noncomputable` `Nat` literals, `Block`/`Block9` constructors, 96-bit cache pages (`baseShift = 2^94`), `Stream9` structs, and `Layout7`/`Dictionary7` tables via `addDecl (.defnDecl ...)` without synthesizing any proofs or adding axioms. Every reconstructed literal is independently checked by the existing `decide +kernel` proofs, shrinking `export_lean9.py --all` output by **20.9×** (`656.87 MB → 31.42 MB` / `29.96 MiB`), `Erdos128` `.olean`s to **`437M`**, and 4-thread `leanchecker -v Erdos128` peak HWM to **`5.16 GiB` (`5.54 GB` dec)**.

### Disjoint Lean File Inventory (`431` `.lean` files total)

| Disjoint category | Files | Notes |
|---|---:|---|
| Hand-written core, entry, audit, `Cert/`, and `Cert9/` files (including 6 `Cert9/Emit*.lean`, excluding generated `Bound43.lean`, `AuditBound43.lean`) | 63 | `7,599` lines (`12` core/entry/audit `3,225` L + `26` `Cert/` `2,267` L + `25` `Cert9/` `2,107` L; adding generated `Bound43.lean` + `AuditBound43.lean` gives the 65-file / `8,396`-line appendix tables) |
| Deterministic generated files from `export_lean9.py --all` | 358 | `31,420,613` bytes (`29.96 MiB`: `355` Zero-Mathlib modules under `Cert9/` including `SharedIdx.lean` + `Bound43.lean` + `AuditBound43.lean` + `Pilot43.lean`) |
| Legacy generated order-8 shared Zero-Mathlib files under `Cert/` | 9 | `Reps.lean`, `Layout.lean`, `Tables.lean`, `Orbits0.lean`–`Orbits5.lean` |
| Pilot audit script | 1 | `AuditPilot43.lean` (`46` lines) |
| **Total** | **431** | **`427`** imported in `Erdos128` closure (umbrella `Erdos128.lean` + **`426`** non-umbrella modules: **`383`** Zero-Mathlib, **`43`** Mathlib-importing) |

Compiled `.olean` disk usage measured cleanly in WSL2 via `du -sh`: **`437M`** total under `.lake/build/lib/lean/Erdos128` (down from `846M` initial and `497M` Phase 1.5).

## Linux (WSL2) and Python Verification Measurements

Measured on Linux under WSL2 `Ubuntu-26.04` (`Linux 6.18.58`, `x86_64-unknown-linux-gnu`, 12 CPUs, 15 GiB RAM, Lean `v4.35.0` `eb6cafb`, Mathlib `v4.35.0` cache) and Windows Python `3.14.7` (NumPy `2.5.4`, SciPy `1.18.1`, solver-free):

| Verification Command | Wall Time | Peak RSS | Outcome |
|---|---:|---:|---|
| Full clean `taskset -c 0-9 lake build Erdos128` (10 cores) | **`29:18`** (`1,758s`; `Bound43` `1.7s`) | **2.72 GiB** (`2,851,296 KiB`) | Exit 0, `1,737` jobs, **`437M`** `.olean`s |
| `lake env lean AuditAxioms.lean` | `10.63s` | **2.49 GiB** (`2,606,416 KiB`) | **`141,288` declarations (`80,750` theorems) across `427` `Erdos128` modules**, strictly `[propext, Classical.choice, Quot.sound]`, 0 warnings, 4 negative controls passed |
| 8-worker per-module standalone `leanchecker <Mod>` across all **426** non-umbrella `Erdos128` modules (`scripts/replay_bound43_parallel.py`) | **`42.32 min`** (`2,539.22s`, `332.16 min` sum time, `7.85×` utilization) | **2.43 GiB** (`2,549,108 KiB` on `Erdos128.Cert.Orbits`) | **`426 / 426` passed** (complete ledger in `docs/replay_bound43.tsv`) |
| Multi-module `LEAN_NUM_THREADS=2 leanchecker -v Erdos128` (all 427 modules, 120s RAM probe) | `120s` probe | **3.12 GiB** (`3.35 GB` dec HWM) | Fits comfortably inside `7.7 GB` (`6.7 GB` avail) |
| Multi-module `LEAN_NUM_THREADS=4 leanchecker -v Erdos128` (all 427 modules, 120s RAM probe) | `120s` probe | **5.16 GiB** (`5.54 GB` dec HWM) | Fits inside `7.7 GB` (`-0.55 GiB` below Phase 1.5; below `1/42` v1 `6.0 GB`) |
| `python -B -m python.erdos128_sdp.export_lean9 --all --check` | `330.3s` | — | `54,652` strict inequalities; `358` files (`31,420,613` bytes) byte-identical |
| `python -B -m python.erdos128_sdp.route_b_cover43_replay` | `62s` | — | `39 / 39` closed slices (`[221, 377]`), zero gaps, uniform bound `< 1/43` |
| `python -B -m unittest discover -s python/erdos128_sdp -t . -p "test_*.py" -v` | `139.7s` | — | **`17 / 17`** tests passed (`6 + 3 + 8`) |
| Frozen `Spec.lean` LF SHA-256 & comment-stripped forbidden-token scan (`431` `.lean` files, `8` tokens) | `9s` | — | `fb550b5856c543d1618fce456d52a43cee533425956dd095f823b68715a486ca`, **0 hits** |

### Replay Trust Boundary and Monolithic `--fresh` Note

We replayed every non-umbrella module (`426/426`) of the `427`-module `Erdos128` import closure using Lean `v4.35.0`'s standalone `leanchecker` (`leanchecker <Mod>`), which uses Lean's own kernel implementation to check each module's replayable declarations against its imported `.olean` environment (complete per-module ledger archived in [`docs/replay_bound43.tsv`](replay_bound43.tsv)). Covering the complete project closure against a consistent build gives compositional replay of all project declarations, conditional on imported external dependency `.olean`s (Lean core / Mathlib) and the Lean implementation. In addition, 120s memory probes of multi-module `leanchecker -v Erdos128` confirm peak HWM of `3.35 GB` decimal at 2 threads and `5.54 GB` decimal at 4 threads, and a 120s probe of monolithic `leanchecker --fresh Erdos128` peaked at `2.79 GB` decimal; full monolithic empty-environment `--fresh` completion wall time remains unmeasured. Separately, the two-slice pilot `Erdos128.Pilot43` passed monolithic `leanchecker --fresh` on Windows in `1h 28m 29s` (`2.585 GB` decimal peak working set).

## Top 10 Slowest Modules in Per-Module Standalone `leanchecker` (`docs/replay_bound43.tsv`)

| Module | Time (s) | Peak RSS (MiB) |
|---|---:|---:|
| `Erdos128.Cert9.Autos7` | 548.6 | 1,491 |
| `Erdos128.Cert9.Extensions` | 541.9 | 838 |
| `Erdos128.Cert9.Orbits3_7` | 201.6 | 898 |
| `Erdos128.Cert9.Orbits3_9` | 201.2 | 886 |
| `Erdos128.Cert9.Orbits3_8` | 200.9 | 901 |
| `Erdos128.Cert9.Orbits3_5` | 200.2 | 899 |
| `Erdos128.Cert9.Orbits3_3` | 200.1 | 887 |
| `Erdos128.Cert9.Orbits3_10` | 199.7 | 888 |
| `Erdos128.Cert9.Orbits3_11` | 199.6 | 895 |
| `Erdos128.Cert9.Orbits3_1` | 199.6 | 899 |
