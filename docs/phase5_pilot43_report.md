# Phase 5 pilot · two order-nine bands at $1/43$

**Fresh kernel replay passed** on Windows in 1 h 28 min 29.434 s. The checker peaked at **2.585 GB** and the sampled process tree at **3.042 GB**. The largest staged build peak was **4.584 GB** across the tree.

The isolated [Lean entry point](../lean/Erdos128/Pilot43.lean) proves `Erdos128.slice9_265_270` and `Erdos128.slice9_291_293` with the existing `Good G 1 43`. Both use the closed density band for $2e(G)/|V|^2$ and triangle-freeness. The empty graph on zero vertices is handled separately. The [main entry point](../lean/Erdos128.lean) keeps the existing $5/211$ and $1/42$ results. These two slices alone do not establish the full $1/43$ bound.

## Exact inputs

The [exporter](../python/erdos128_sdp/export_lean9.py) replays both archives, lifts the integer factors, clears the remaining denominators, and compares each layer against the sparse integer tensors. It also reads all 1,640 old streams and checks the projected scores on all 1,897 hosts. There is no rounding. Widths count magnitude bits.

| Band (thousandths) | Factors | Rows | Density rows | Splits at 6 / 7 | Raw factor / scalar | Factor scale | Cleared factor / scalar | Matrix / slot |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| [265–270](../python/erdos128_sdp/evidence/cover43/265_270.json.gz) | 250 | 1,130 | 290 | 5 / 835 | 37 / 49 | 5 | 39 / 62 | 77 / 79 |
| [291–293](../python/erdos128_sdp/evidence/cover43/291_293.json.gz) | 560 | 3,073 | 273 | 0 / 2,800 | 42 / 57 | 1 | 42 / 71 | 86 / 87 |

At the common $9!$ denominator the archived order-eight contribution includes a factor of nine. After scaling the factors by $s$ and the scalars by $s^2$, Lean checks $(9 C_9 + \sum_j C_8(\mathrm{del}_j))s^2/9$. The maximum is **−2,571,244,208,312,200,800** for A and **−40,913,544,583,692,689,760** for B. The integer gaps use different scales.

## Kernel argument

* [Boards](../lean/Erdos128/Cert9/Boards.lean) uses the existing eight-board cover and all 256 neighbourhood masks per representative. The extra point occupies position zero. Each independent extension has a checked nine-position permutation. The 17,073 deletion witnesses induce eight-position permutations. [Marginal](../lean/Erdos128/Cert9/Marginal.lean) proves the with-replacement sum identity with multiplier $9|V|$ and uses the old six orbit shards to check just 410 upper bounds per slice.
* [Tiles](../lean/Erdos128/Cert9/Tiles.lean) separates the root order, the two free orders and the exchange of halves. [Trace](../lean/Erdos128/Cert9/Trace.lean) checks an existentially hidden permutation and location for each tile, including both bridge directions and all stabilizer lanes. A mismatched tile contributes to a forbidden digit. [Replay](../lean/Erdos128/Cert9/Replay.lean) proves the identity for a symmetric evaluator. The exporter explicitly locates the identity in the sorted automorphisms. Assuming the first lane was the identity initially failed kernel verification on host 24.
* [Wide](../lean/Erdos128/Cert9/Wide.lean), [Linear](../lean/Erdos128/Cert9/Linear.lean) and [Matrix](../lean/Erdos128/Cert9/Matrix.lean) use radix $2^{128}$ with biases $2^{48}$ for factors and $2^{112}$ for matrix entries. The checked Gram bound is $2^{104}$ and both unsigned linear parts are below $2^{110}$. For a fixed first coordinate each part is affine in the second translated level. Two packed vectors therefore suffice per cut. Both bridge matrices are checked once per block. The [scan](../lean/Erdos128/Cert9/Scan.lean) uses a checked stabilizer sum biased by $2^{126}$, with 24-bit dictionary references and counts, 10-bit flag indices and 16-bit lanes. No cut traversal occurs during the host scan.

| Root size | Max dimension | Raw matrix entries | Dictionary pairs | Stabilizer lanes checked per slice | Weighted host records |
|---:|---:|---:|---:|---:|---:|
| 1 | 35 | 1,225 | 630 | 630 | 186,386 |
| 3 | 308 | 139,889 | 21,294 | 79,944 | 631,281 |
| 5 | 650 | 999,171 | 75,251 | 852,146 | 332,451 |
| 7 | 128 | 196,835 | 41,086 | 905,624 | 41,086 |

Every raw pair occurs for roots 3 and 5. The empty five-root block has only four factors, or 2,600 integers against 422,500 dense entries. Storing those two families densely at 192 bits would cost 27,337,440 bytes per slice before Lean overhead. B stores 30,917 factor coordinates for the two families, forms packed Gram rows on demand and retains one sum per dictionary pair. Their four data and cache files total 3,603,712 compiled bytes. A imports only the seven-root family and the eight-board marginal.

## Windows measurements

Measured on Windows x64 with Lean 4.35.0 (`eb6cafb`), Python 3.14.7, NumPy 2.5.4, SciPy 1.18.1 and psutil 7.2.2. All commands used `LEAN_NUM_THREADS=2`. Times use a monotonic clock. **Process** is the largest Windows peak working set observed for any process in the command tree. **Tree** is the maximum simultaneous sum sampled roughly every 0.1 s, including Lake and excluding the monitor. Sampling can miss short spikes and count shared pages twice. Sizes are bytes, with decimal GB.

The existing order-eight dependencies were built first. To limit concurrent heavy jobs, I built the new modules in stages with at most two heavy targets at a time. The table sums successful Lake command times, including startup, and takes the maximum peak in each group. It excludes development tests, failed attempts, exporter time and gaps between commands. Build logs account for each of the 93 new modules exactly once. The last build compiled only the entry point.

| Stage | Lake calls | Modules | Seconds | Process | Tree | New `.olean` bytes |
|---|---:|---:|---:|---:|---:|---:|
| Shared order nine | 35 | 74 | 3,255.190 | 2,482,614,272 | 4,583,989,248 | 62,027,992 |
| A incremental | 3 | 6 | 255.466 | 1,462,697,984 | 3,156,951,040 | 13,791,184 |
| B incremental | 7 | 12 | 665.486 | 1,728,397,312 | 3,159,334,912 | 21,550,592 |
| `lake build Erdos128.Pilot43` | 1 | 1 | 8.220 | 1,233,973,248 | 1,756,635,136 | 38,120 |
| **Staged total** | **46** | **93** | **4,184.362** | **2,482,614,272** | **4,583,989,248** | **97,407,888** |

The common foundation and seven-root work took 1,042.434 s including the small `Layout1` target built alongside `Dictionary7`. The remaining odd-root work took 2,212.756 s. The 40 shared orbit shards account for 40,431,440 compiled bytes. New Lean module sources total 83,979,669 bytes. The largest compiled module is `Data291R7` at 8,002,592 bytes.

For A and B respectively, the seven-root and even data took 74.396 / 112.882 s, the seven-root cache paired with the even checks took 141.741 / 133.795 s, and the combined host inequalities took 39.329 / 250.516 s. B's additional three families took 168.293 s for data and caches. The last scan scales with weighted host records, independent of the number of cuts once the cache is proved.

## Verification

Use the pinned Windows toolchain on `PATH`, set `LEAN_NUM_THREADS=2` and `OPENBLAS_NUM_THREADS=1`, run Python at the repository root and Lake in `lean/`. Running the exporter without `--check` regenerates 82 files. All commands below exited with code 0.

| Command | Seconds | Process | Tree |
|---|---:|---:|---:|
| `python -B -m python.erdos128_sdp.export_lean9 --check` | 47.906 | 815,366,144 | 788,320,256 |
| `lake env leanchecker --fresh Erdos128.Pilot43` | 5,309.434 | 2,584,956,928 | 3,042,447,360 |
| `lake env lean AuditPilot43.lean` | 8.420 | 1,403,740,160 | 1,859,874,816 |
| `lake build Erdos128` (cached regression check) | 3.057 | 479,076,352 | 479,076,352 |
| `lake env lean AuditAxioms.lean` (existing results) | 9.202 | 1,209,769,984 | 1,666,469,888 |

The [audit](../lean/AuditPilot43.lean) examined 48,043 declarations, including 37,858 proofs, in 124 imported project modules. It selects by defining module and includes private and generated constants. Both public theorems depend on exactly `[propext, Classical.choice, Quot.sound]`. Both negative controls kernel-check that adding one to slot zero invalidates its equality, using A's seven-root dictionary and B's five-root dictionary. The prior audit passed for 16,232 theorems in 82 modules. A second byte check with `PYTHONHASHSEED=1` also passed.

The forbidden-token scan found zero hits in all 174 Lean files under `lean/Erdos128/`, the umbrella and the pilot audit. [Spec.lean](../lean/Erdos128/Spec.lean) retains LF SHA-256 `fb550b5856c543d1618fce456d52a43cee533425956dd095f823b68715a486ca`. Lake replayed existing import warnings and three unused-binder warnings in generated single-page lookups in `Layout5` and `Layout7`.

## Scaling to the 39-slice cover

**The 7.7 GB target looks feasible, with Linux replay still to measure.** A separate width check on all [39 archives](route_b_cover43_report.md) lifted the factors and used the smallest positive integer $s$ whose square clears all scalar denominators in each slice. Maxima were 40 even-root and 44 odd-root factor bits, 76 scalar bits, 43 factors per block and translated level 20. Bounding both translated levels by 32 puts the unsigned seven-root offsets within 93 bits. The even-root factors in [280, 284] use all 40 available magnitude bits. These checks concern the encoding only. The remaining 37 slices have no Lean pilot proof here.

* **Disk and build time.** Allow A's size for each of the eight seven-root slices and B's for each of the 18 odd-root slices. Using the largest existing order-eight data/check/slice trio (6,563,320 bytes) for each of the 13 remaining bands gives 645.6 MB of new `.olean` files including shared code. Charging A for those 13 too gives 739.6 MB. With the latter mix the staged time model is $3255.190 + 21(255.466) + 18(665.486) + 8.220$ seconds, about **5.72 hours**. This omits final assembly and assumes constant cost within each tier. Some seven-root slices have more cuts than A.
* **Replay memory.** The larger model adds 642,183,744 bytes to this pilot. As a sensitivity test, add one, three or five times that delta to the measured checker peak for files, retained kernel objects and overhead, holding transient reduction memory fixed. Multiplying by the prior Linux/Windows ratio (user's 3.06 GiB WSL2 RSS divided by [2,419,982,336 Windows bytes](phase4_bound5_211_report.md)) gives **4.38, 6.13 or 7.87 GB** respectively. The last scenario exceeds the limit. These multipliers are illustrative. Working set, Linux RSS and runner memory accounting differ. Measure a larger mixed batch on Linux before committing to one full-cover replay.

<details>
<summary>Reproduce the staged build from Git Bash in lean/ with existing order-eight dependencies</summary>

```bash
set -e
export LEAN_NUM_THREADS=2 OPENBLAS_NUM_THREADS=1
build_cert9() { lake build "${@/#/Erdos128.Cert9.}"; }
build_orbits() {
    for ((i=0; i<$2; i+=2)); do
        build_cert9 "Orbits${1}_$i" "Orbits${1}_$((i+1))"
    done
    build_cert9 "Shared$1"
}
build_cert9 Extensions Deletions
build_cert9 Autos7 Lanes7
build_cert9 Replay
build_cert9 Scan Marginal
build_cert9 Dictionary7 Layout1
build_cert9 Dictionary3
build_cert9 Dictionary5
build_orbits 7 4
build_cert9 Data265R7 Data265Even
build_cert9 Cache265R7 Even265
build_cert9 Checks265
build_cert9 Dictionary1 Autos1
build_cert9 Autos3 Autos5
build_cert9 Lanes3 Lanes5
build_cert9 Lanes1
for r in 3 5 1; do build_orbits "$r" 12; done
build_cert9 Data291R7 Data291Even
build_cert9 Cache291R7 Even291
build_cert9 Data291R3 Data291R5
build_cert9 Data291R1
build_cert9 Cache291R3 Cache291R5
build_cert9 Cache291R1
build_cert9 Checks291
lake build Erdos128.Pilot43
```

</details>
