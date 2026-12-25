# Route B, Step 2 · The `5/211` bound for all graph orders

For every finite triangle-free graph on $n$ vertices there is a set of at least $\lfloor n/2\rfloor$ vertices spanning at most $5n^2/211$ edges. This improves $1/42$ by $1/211$ in relative terms. The conjecture asks for $1/50$.

**Fresh kernel replay passed** in 989.740 s on Windows. The peak working set was **2.420 GB** for leanchecker and **2.878 GB** for the sampled process tree. The clean build peaked at **4.072 GB** across the tree. The Windows replay is below the 6.5 GB target. Linux RSS on the 7.7 GB certXiv runner remains to be measured separately.

[`Bound5_211.lean`](../lean/Erdos128/Bound5_211.lean) exports the following theorems in `Erdos128`.

```lean
middle_bound_5_211       : MiddleBound 5 211 221 377
bound_5_211              : SparseHalfBound 5 211
erdos_128_constant_5_211 : Erdos128RationalBound 5 211
```

The 14 closed bands meet exactly at their endpoints. Their proofs work without the two additional caps in `MiddleBound`. [`middle_5_211`](../lean/Erdos128/Middle.lean) applies `low_density_43`, `high_density_43` and `reduction_43` using $211 \le 5\cdot43$. [`Bound42.lean`](../lean/Erdos128/Bound42.lean) keeps `bound_42`, `erdos_128_constant_42` and `middle_bound_42` by weakening the new result, since $5\cdot42 \le 211$.

## Exact cover

[`export_lean.py`](../python/erdos128_sdp/export_lean.py) rechecks each [archived witness](../python/erdos128_sdp/evidence/route_b/), rounds once at denominator $D$, rechecks the integers and compares every exported column with the sparse tensors. Lean independently checks the factors, packed rows, orbit counts and strict inequalities with `decide +kernel`. No Python step is needed by Lake.

Endpoints are thousandths of $2e(G)/n^2$. For each of the **410 columns per slice**, the score $C_j$ includes the square of the denominator-clearing multiplier $m$. The positive integer gap $-\max_j C_j$ depends on this scale. Blocks count nonempty Gram factorizations. Cuts count six-root splits, separately from the two density bounds.

| Slice | $D$ | $m$ | Blocks | Factors | Cuts | Density rows | $-\max_j C_j$ | Data bytes |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| [221–270](../lean/Erdos128/Cert/Slice221.lean) | $10^6$ | 1 | 44 | 350 | 26 | 6 | 3998646561248640 | 3,723,769 |
| [270–285](../lean/Erdos128/Cert/Slice270.lean) | $10^7$ | 1 | 43 | 312 | 84 | 2 | 3953249450819812320 | 3,619,644 |
| [285–292](../lean/Erdos128/Cert/Slice285.lean) | $10^7$ | 1 | 38 | 292 | 104 | 4 | 3484032477778016640 | 3,428,906 |
| [292–297](../lean/Erdos128/Cert/Slice292.lean) | $10^7$ | 1 | 37 | 278 | 119 | 7 | 2153076173100357120 | 3,344,315 |
| [297–301](../lean/Erdos128/Cert/Slice297.lean) | $10^8$ | 1 | 36 | 274 | 127 | 8 | 399970843704735897840 | 3,286,217 |
| [301–305](../lean/Erdos128/Cert/Slice301.lean) | $10^7$ | 1 | 39 | 259 | 136 | 7 | 3802151500882731360 | 3,312,599 |
| [305–310](../lean/Erdos128/Cert/Slice305.lean) | $10^7$ | 5 | 35 | 252 | 146 | 6 | 100350227952691164000 | 3,260,298 |
| [310–315](../lean/Erdos128/Cert/Slice310.lean) | $10^7$ | 5 | 34 | 258 | 136 | 8 | 92042212690879920000 | 3,291,565 |
| [315–322](../lean/Erdos128/Cert/Slice315.lean) | $10^7$ | 1 | 34 | 259 | 122 | 11 | 3488961636351757440 | 3,312,015 |
| [322–330](../lean/Erdos128/Cert/Slice322.lean) | $10^7$ | 1 | 38 | 265 | 115 | 11 | 3873072351254752800 | 3,405,540 |
| [330–340](../lean/Erdos128/Cert/Slice330.lean) | $10^6$ | 1 | 38 | 245 | 107 | 10 | 13907512258626816 | 3,402,679 |
| [340–352](../lean/Erdos128/Cert/Slice340.lean) | $10^7$ | 5 | 30 | 235 | 130 | 12 | 95073865756301580000 | 3,178,487 |
| [352–370](../lean/Erdos128/Cert/Slice352.lean) | $10^7$ | 2 | 30 | 213 | 123 | 12 | 13762373955721574400 | 3,133,849 |
| [370–377](../lean/Erdos128/Cert/Slice370.lean) | $10^7$ | 5 | 40 | 184 | 88 | 16 | 51394561844830638000 | 3,436,209 |
| **Total** | | | 516 | 3,676 | 1,563 | 120 | | 47,136,092 |

The exporter retained all 3,676 factors. Of 1,793 archived scalar rows, 110 split multipliers rounded to zero. The 1,683 remaining rows consist of 1,563 splits and 120 density rows. The smallest ratio margin reported by the integer checker after quantization was about $4.5334\times10^{-7}$ on $[305,310]$ in the table.

## Kernel checks and size

* [`Cut.identity`](../lean/Erdos128/Cert/Values.lean) connects the signed integer evaluation to `splitTerm num den`. [`cut_parts`](../lean/Erdos128/Cert/Fast.lean) proves the fast expansion with $K=\mathrm{den}\cdot h-8000\cdot\mathrm{num}$. At $5/211$ this is $211h-40000$. The fallback handles $K<0$. [`estimate_ge`](../lean/Erdos128/Cert/Accum.lean) proves that truncation can only increase the tested score.
* The six shared orbit files occupy 7,839,293 bytes. The 1,640 trace proofs verify 988,416 events grouped into 221,790 weighted records. The shared proofs quantify the two large witnesses existentially. [`negative`](../lean/Erdos128/Cert/Finish.lean) opens them once in the generic argument, so the 5,740 column proofs need only the shared theorems. The compiled checks for slice 297 occupy 1,086,256 bytes, compared with 4,111,312 bytes per slice across the old six shards.
* Each slice has three generated modules. The 14 `Data` files occupy 47,136,092 bytes, the `Checks` files 863,702 and the `Slice` files 192,528. All 51 generated sources together occupy 56,739,971 bytes. A constant biased row for each of the 156 empty Gram blocks saves 5,465,304 bytes versus emitting the full row trees. The matrix checks still run. The old eight certificates and five-root transport are gone.

The clean project has 137,246,544 bytes of `.olean` files. The 14 compiled `Checks` modules account for 15,207,584 bytes, down from 32,890,496 across the previous eight slices.

## Windows measurements

Runs on 24–25 December 2026 used Windows 11 x64, Lean 4.35.0 (`eb6cafb`), Python 3.14.7, NumPy 2.5.4, SciPy 1.18.1 and psutil 7.2.2. The pinned Windows toolchain directory was first on `PATH`, with `LEAN_NUM_THREADS=2`. Lake commands ran in `lean/`, the rest in the repository root. The full build reused external packages only. The verification script reused the full build. Every command below exited with code 0.

Wall time uses a monotonic clock around the entire command. **Process** is the largest Windows `PeakWorkingSetSize` observed among the command and its descendants. **Tree** is the maximum sum of simultaneous working sets sampled about every 0.1 s, including Lake. It can count shared pages more than once and miss brief spikes. The monitor is excluded. All GB are decimal.

The pilot used `--slices 297` first. Its incremental build included all six shared orbit modules and the three numerical modules after building the generic proofs. It passed fresh replay before the other 13 slices were generated. The Python tests and a column spot check ran during this pilot replay. The full build followed `lake clean Erdos128Cert`, with all 82 project modules rebuilt and eight module-system import warnings. All 51 generated files matched byte for byte. The script's four small graph probes and all six unit tests passed.

| Command | Wall s | Process bytes | Tree bytes |
|---|---:|---:|---:|
| `lake build Erdos128.Cert.Slice297` | 260.174 | 1,585,946,624 | 3,283,247,104 |
| `lake env leanchecker --fresh Erdos128.Cert.Slice297` | 565.494 | 2,521,579,520 | 2,979,160,064 |
| `python -B -m python.erdos128_sdp.export_lean --slices all` | 59.266 | 699,977,728 | 671,105,024 |
| `python -B -m python.erdos128_sdp.export_lean --slices all --check` | 56.476 | 700,182,528 | 640,520,192 |
| `lake build Erdos128` | 991.268 | 2,539,421,696 | 4,072,050,688 |
| `lake env lean AuditAxioms.lean` | 8.127 | 1,210,261,504 | 1,665,728,512 |
| `lake env leanchecker --fresh Erdos128` | 989.740 | 2,419,982,336 | 2,877,816,832 |
| `pwsh -NoProfile -ExecutionPolicy Bypass -File scripts/verify_all.ps1 -IncludePythonChecks` | 13.897 | 1,210,138,624 | 1,860,235,264 |
| `python -B -m unittest python.erdos128_sdp.test_sdp` | 7.985 | 233,783,296 | 203,194,368 |

## TCB-0 audit

[`AuditAxioms.lean`](../lean/AuditAxioms.lean) checks all 14 slices, the assembled bounds and every theorem declaration by defining module, including private and generated auxiliaries. The 82 imported project modules match the 82 project sources and compiled modules. All 14 slices and both sets of exported bounds have the same three dependencies. As a negative control, the audit also checks that changing only the numerator to 1 makes column 0 of slice 297 fail.

```text
'Erdos128.middle_bound_5_211' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos128.bound_5_211' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos128.erdos_128_constant_5_211' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos128.bound_42' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos128.erdos_128_constant_42' depends on axioms: [propext, Classical.choice, Quot.sound]
Checked dependencies of 16232 theorem declarations in 82 Erdos128 modules.
```

The verification script scanned all 83 Lean files including the audit and found zero forbidden tokens. The frozen [`Spec.lean`](../lean/Erdos128/Spec.lean) is unchanged. Its LF SHA-256 is `fb550b5856c543d1618fce456d52a43cee533425956dd095f823b68715a486ca`.
