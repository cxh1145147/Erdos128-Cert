# Route B · Order-nine projected PSD probe

**$1/43$ clears the entire closed interval $[0.300,0.301]$.** At fixed $\rho=0.300$ the certified upper rounds up to 0.0232449660, below $1/43$ by about $1.0848\times10^{-5}$. The fixed relaxation admits a rational point above $23/1000$. On **$[0.300,0.305]$**, the enlarged projections admit a point above $1/43$ even with every archived split. The [kernel-verified $5/211$ theorem](phase4_bound5_211_report.md) remains the full-band result.

All seven sampled fixed densities clear $1/43$. At 0.340 the upper also clears $23/1000$. The proof at 0.300 uses all 14 five-root types, all three three-root types and the 35-dimensional one-root cone.

**The three-root family is necessary in the winning fixed system.** Removing only these cones from [fixedplus](../python/erdos128_sdp/evidence/route_b_root5/fixedplus_upper.json.gz) gives a [positive integer point](../python/erdos128_sdp/evidence/route_b_root5/without3_point.json.gz) with floor 0.0232561595. The checker matches all 2,900 splits and all fourteen 32-row five-root bases exactly. The point passes the full one-root test. At the proof target $50/2151$ it fails precisely 35 of the three-root squares, with no failed five-root square or split. A different five-root basis could change this conclusion.

## What the witnesses decide

The stems in this table identify pairs of `_point.json.gz` and `_upper.json.gz` files in [the evidence directory](../python/erdos128_sdp/evidence/route_b_root5/). Decimal endpoints round **outward** to ten places. **U** means a strict integer separation below that threshold. **P** means a strictly positive rational host distribution feasible at that threshold for the indicated finite system. The point includes every split and lifted direction used by its upper witness. Different stems can have different bases and cuts. **Larger upper-only proofs supersede the P results for $1/43$ at 0.290, 0.295 and [0.300,0.301].**

| Ordered density $\rho$ | Stem | $k_3,k_5$ | Floor ↓ | Upper ↑ | $1/43$ | $23/1000$ | $1/44$ | $1/45$ |
|---|---|---|---:|---:|:---:|:---:|:---:|:---:|
| 0.280 | grid280 | 16,12 | 0.0232016291 | 0.0232353774 | U | P | P | P |
| 0.290 | grid290 | 16,12 | 0.0233003242 | 0.0233132269 | P | P | P | P |
| 0.295 | grid295 | 16,12 | 0.0232761410 | 0.0233039052 | P | P | P | P |
| 0.300 | fixed12 | 16,12 | 0.0232754438 | 0.0232913154 | P | P | P | P |
| 0.300 | drive | 37,31 | 0.0232009475 | 0.0232557767 | U | P | P | P |
| **0.300** | **fixedplus** | **38,32** | **0.0232201441** | **0.0232449660** | **U** | **P** | **P** | **P** |
| 0.305 | grid305 | 16,12 | 0.0232012328 | 0.0232555977 | U | P | P | P |
| 0.3125 | grid3125 | 12,10 | 0.0232005893 | 0.0232323090 | U | P | P | P |
| 0.340 | grid340 | 16,12 | 0.0227293413 | 0.0228272647 | U | U | P | P |
| [0.300,0.301] | thin | 18,14 | 0.0232560499 | 0.0232880943 | P | P | P | P |
| [0.300,0.305] | narrow | 16,12 | 0.0233510926 | 0.0233857836 | P | P | P | P |
| **[0.300,0.305]** | **narrowplus** | **31,27** | **0.0233217389** | **0.0233644396** | **P** | **P** | **P** | **P** |
| [0.300,0.310] | wide | 12,10 | 0.0234515076 | 0.0234887200 | P | P | P | P |

With $k_3=16,k_5=12$, the largest sampled fixed floor occurs at 0.290 and its bracket overlaps 0.295. Adding 58 directions per root during recovery gave **$k_3=74,k_5=70$**. [big290](../python/erdos128_sdp/evidence/route_b_root5/big290_upper.json.gz) certifies 0.0232557537 with $\max C=-295276903757808837120$ at $1/43$. [big295](../python/erdos128_sdp/evidence/route_b_root5/big295_upper.json.gz) certifies 0.0232557692 with $\max C=-254898408596335076160$. These bounds target a specific threshold. They give no ranking of the true optima. An interval point need not obey the 145 fixed-density equations at its mean density. The worst density and the optimum with all raw PSD cones remain open.

The [earlier single-square point](route_b_step1_probe.md) had minimum ratio just above 0.02326811. That number was the value at **one** feasible point. It gave no upper estimate for the optimum. The new interval point `narrowall` has a larger minimum ratio even after retaining that square and checking the legacy splits.

**Where the interval search stopped.** On $[0.300,0.305]$, `narrowall` and [narrowplus](../python/erdos128_sdp/evidence/route_b_root5/narrowplus_upper.json.gz) give the bracket **[0.0233218532, 0.0233644396]** with the archived split union and $k_3=31,k_5=27$. All four requested targets are below this floor. Two additional 40-step recovery attempts at $1/43$ added 58 and 92 directions per root to the $(16,12)$ checkpoint. Neither reached strict negativity. Attempts at $28/1203$ and $49/2103$ also failed. Those larger bases have no matching primal obstruction here. Their feasibility remains undecided.

### Closed intervals proved at $1/43$

Each of these upper-only witnesses starts at $3/10$. The endpoints below are exact. The search first solved at $121/403$, then reused the dual while changing the upper density in **both** the density conditions and the fractional split rows. Every endpoint has its own integer check. These are overlapping intervals.

| Stem | Right endpoint | Approximate density | $k_3,k_5$ | $-\max_j C_j$ at $1/43$ |
|---|---:|---:|---:|---:|
| sliver | 121/403 | 0.30024814 | 39,33 | 3845552768230934880 |
| smallsliver | 121/403 | 0.30024814 | 35,29 | 14330207764726166779200 |
| medium | 76/253 | 0.30039526 | 44,38 | 33182189448179436294912 |
| half | 61/203 | 0.30049261 | 46,40 | 271084537026746867520 |
| ext | 49/163 | 0.30061350 | 51,45 | 176481389084565362400 |
| step | 77/256 | 0.30078125 | 60,54 | 308270614136764154400 |
| **reach** | **301/1000** | **0.30100000** | **70,64** | **33209213779922692789008** |

The [reach certificate](../python/erdos128_sdp/evidence/route_b_root5/reach_upper.json.gz) gives a weak upper of $33379580499386972562522371/1435324310418864092774400000$, below 0.0232557759. The search solved only $20\times20$ and $14\times14$ projected cones for $r=3,5$ on this path. It added 50 more directions per root during dual recovery. No large-cone solver accuracy assumption is required.

## What changed

* [Odd flags](../python/erdos128_sdp/odd_flags.py) construct the $1+4+4$ and $3+3+3$ histograms from the labelled representatives in `Nine`. Only free positions are canonicalized. The checker tests symmetry, orbit-weighted column mass $9!$, and the integer identity $D M_9=k M_8\,\mathrm{proj}$ for deletion of one of the $k$ positions in the second flag. The independently enumerated eight-position table has halves $k,k-1$. The 14 five-root blocks use [the existing seven-root folding](../python/erdos128_sdp/root5.py). An iid two-vertex test checks all 18 raw blocks including collisions.
* [Search](../python/erdos128_sdp/route_b_root5.py) includes the entire 35-dimensional one-root cone. For each root type with $r=3,5$ it imposes $V M V^\top\succeq0$. It refreshes an integer row basis from the most negative raw eigendirections and the previous lifted dual factors, then separates fractional masks and tangents. With $k_3=16,k_5=12$ this adds $630+3(136)+14(78)=2{,}130$ triangle entries to the 574 standard cones. Row normalization is numerical only.
* [Recovery](../python/erdos128_sdp/route_b_root5_recover.py) trims scalar and square contributions, expands the active factors along preconditioned residuals outside the basis and jointly adjusts surviving factors and multipliers by Gauss–Newton steps. This can cross a threshold missed by the small-cone solve. The last fixed search estimate was 0.02325806 before expansion. Estimates and solver statuses have no role in replay.
* [Integer replay](../python/erdos128_sdp/route_b_root5_replay.py) forms $uV$ over Python integers **before** building the raw Gram matrix. It uses the existing `Band.verify` to sum both orders of every Gram entry and the signed equalities and nonnegative inequalities. With $9p_8=\mathrm{proj}\,p_9$, it checks $C=9C_9+\mathrm{proj}^\top C_8$ on all **1,897** hosts. Each upper passes $\max_j C_j<0$ at the stored rational target. Moving the target down to the first zero column using the exact slopes gives the rational weak upper in `checked.bound`. The two main $(T,\max C)$ pairs are $(50/2151,-298530907318532740320)$ and $(5/214,-32845177743095561600160)$.
* [Point search](../python/erdos128_sdp/route_b_root5_point.py) snaps the weights to exact equations. Replay checks 410 + 1,897 positive integers, the marginal, 145 density equations or 290 inequalities, all split slopes and ratios, 48 raw order-eight blocks, 398 standard order-nine symmetry blocks and all 18 new cones. It uses integer Schur complements. At fixed density it verifies the known nullspaces before adding a positive Gram on those spaces, including five symmetrized edge-minus-density directions for the one-root block.

## Additional separation

All paired points pass the old 24-entry $g=126$ square, 2,022 degree and 9,769 majority-independent-set rows conditioned on eight positions at cap $377/1000$, and 20,725 [three-free completions](../python/erdos128_sdp/three_free.py). For disjoint independent sets $I,J$ from neighborhoods or two-of-three majorities, put $D=(I\cup J)^c$ and $h=1/2-|I|$. Filling $I$ with fraction $h/|D|$ of $D$ and applying weighted Mantel gives $16T|D|\le16h\,e(I,D)+4h^2|D|$ with ordered edge mass. The program checks the three-draw marginal and contracts the resulting integer tensors. Minimum ratios exceed 0.02968 for `fixedplus` and 0.02963 for `narrowplus`. None of the upper proofs needs these extra assumptions.

**Repricing all 31,658 earlier split choices** changes the `fixedplus` floor to 0.0231569233 and the `narrowplus` floor to 0.0232355632, both rounded down. The latter falls below $1/43$. After adding the 800 lowest-ratio missing rows and solving again in the same spaces, [narrowall](../python/erdos128_sdp/evidence/route_b_root5/narrowall_point.json.gz) passes the entire union at **0.0233218532** and `peakall` at **0.0232765209** for 0.290. The latter solver run ended in `NumericalError`. Its saved integer point passed the same positivity, equation, cone, cut and union tests. The original smaller `narrow` point also passes the union at 0.0233226855.

On $[0.300,0.301]$ the analogous `thinall` point drops to 0.0232471708 under the union. Adding 400 further rows and solving again produces `thinunion` with union floor 0.0232753711. This point passes all 18 additional cones in the smaller system. At $1/43$ it even passes every split in `reach`. **69 five-root squares and 38 three-root squares in the actual proof are negative** on that point.

The same check at each winning proof's stored target finds **zero** failed splits for `peakall` versus `big290`, `grid295` versus `big295` and `fixed12` versus `fixedplus`. The counts of negative $(r=3,r=5)$ squares are respectively $(25,56)$, $(28,63)$ and $(38,74)$.

**Limit of P.** The `--stress` check produces integer vectors with strictly negative raw quadratic form at `fixedplus` in all three $r=3$ blocks and 13 of 14 five-root blocks. At `narrowplus` and `narrowall` it finds violations in all 17. These exact rejections leave room for stronger subspaces. No point is asserted to be a graph distribution or a feasible point for the full order-nine PSD family.

## Trimming and Lean cost

Counts below undo the standard symmetry splits and the new projections. Each $r$ column gives **raw roots / factors**. Totals and entries include $r=0,2,4$. Bits are maximum absolute factor / scalar widths after lifting. The last column counts split rows + density rows. Marginal substitution costs no stored multiplier.

| Upper stem | $r=1$ | $r=3$ | $r=5$ | $r=6$ | $r=7$ | Factors | Entries | Bits | Scalars |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| small280 | 1/15 | 3/31 | 14/65 | 0/0 | 49/161 | 320 | 27,756 | 37/50 | 720+145 |
| big290 | 1/24 | 3/48 | 14/140 | 8/18 | 93/782 | 1,150 | 77,543 | 40/55 | 3,524+145 |
| big295 | 1/24 | 3/46 | 14/146 | 8/21 | 96/786 | 1,150 | 79,501 | 40/54 | 3,444+145 |
| smallfixed | 1/17 | 3/37 | 14/101 | 0/0 | 57/280 | 480 | 41,384 | 40/59 | 1,400+145 |
| fixedplus | 1/20 | 3/45 | 14/131 | 4/6 | 76/495 | 780 | 62,151 | 40/59 | 2,900+145 |
| grid305 | 1/14 | 3/28 | 14/75 | 0/0 | 48/197 | 360 | 31,966 | 40/54 | 1,100+145 |
| small3125 | 1/14 | 3/18 | 12/34 | 0/0 | 54/206 | 320 | 20,840 | 36/51 | 820+145 |
| small340 | 1/15 | 3/23 | 13/48 | 0/0 | 48/228 | 350 | 25,291 | 40/57 | 1,100+145 |
| sliver | 1/21 | 3/48 | 14/142 | 4/4 | 81/510 | 800 | 67,165 | 40/58 | 2,850+290 |
| smallsliver | 1/15 | 3/41 | 14/101 | 0/0 | 59/318 | 520 | 44,587 | 43/65 | 1,600+290 |
| medium | 1/21 | 3/50 | 14/151 | 5/8 | 85/553 | 860 | 71,644 | 43/65 | 3,100+290 |
| half | 1/23 | 3/51 | 14/153 | 5/8 | 87/566 | 880 | 72,768 | 40/58 | 3,150+290 |
| ext | 1/23 | 3/54 | 14/159 | 7/13 | 91/639 | 980 | 78,075 | 40/58 | 3,200+289 |
| step | 1/23 | 3/54 | 14/163 | 7/16 | 91/659 | 1,010 | 80,333 | 40/58 | 3,250+287 |
| reach | 1/23 | 3/57 | 14/168 | 10/24 | 92/739 | 1,120 | 86,324 | 43/65 | 3,294+286 |
| narrowplus | 1/18 | 3/38 | 14/109 | 2/2 | 77/484 | 720 | 53,886 | 43/64 | 2,600+290 |

`smallfixed` checks directly at $1/43$ with $\max C=-329542676092218339072$. Compared with `drive` at that same target, it cuts 850 factors to 480 and 3,000 splits to 1,400. The other compact witnesses check $1/43$ at 0.280 and 0.3125 and $23/1000$ at 0.340. Both six- and seven-root masks were searched. Among the listed upper proofs, only `big290` retains a six-root split, with root mask 120. Its remaining 3,523 splits use seven roots. No minimality claim is made.

## Path to a cover

[Middle.lean](../lean/Erdos128/Middle.lean) uses the endpoints from [LowDensity.lean](../lean/Erdos128/LowDensity.lean) and [HighDensityIndep.lean](../lean/Erdos128/HighDensityIndep.lean). The remaining **open** intervals for $1/43$, $23/1000$, $1/44$ and $1/45$ respectively are $(0.221,0.377)$, $(0.218,0.379)$, $(0.215,0.381)$ and $(0.209,0.385)$. The cap tests used the strongest of the four caps. No upper depends on choosing it.

1. Start the next interval searches around 0.290 and 0.295 with the successful large lifts. Test adjoining rational endpoints in both directions, then use adaptive bisection. The 28-direction expansion failed at both densities before the 58-direction expansion succeeded. A failed search supplies no lower bound. Use the smaller projections for discovery and enlarge during recovery.
2. For a TCB-0 pilot, start with the closed interval `smallsliver`. Prove the nine-position atlas, deletion marginal and with-replacement flag products once. Generate raw integer factors or verify each $uV$ by integer multiplication. Reuse the split inequality and prove the seven-root transport. Keep density endpoints rational. The compact interval needs 65-bit scalar magnitudes, so a single 64-bit word is insufficient.
3. Budget for the shared histograms. The $r=1,3,5$ families have total dimensions 35, 603 and 3,191 and **7,721,217** ordered nonzero contributions across 1,140,285 Gram entries. Share or shard these by root and host. Test factor packing and scalar accumulation against the measured widths before generating a band. Even the compact interval uses more split rows than the 1,563 in all 14 existing $5/211$ slices combined. No order-nine kernel timings are available.

## Replay and reproduction

Run from the repository root. These runs used Windows Python 3.14.7, NumPy 2.5.4, SciPy 1.18.1 and Clarabel 0.11.1. Replay needs NumPy and SciPy and imports no conic solver. `--stress` uses floating eigenvectors to propose extra tests and checks each reported rejection over the integers. `--challenge` evaluates the given upper certificate's actual integer squares and split rows on another point.

All **44** archived files passed solver-free replay, comprising 26 uppers, 17 points matched to uppers and one three-root omission control. The directory pass covered the first 41 files. Separate replays included the two large fixed proofs and the control. The six original tests, three [new tests](../python/erdos128_sdp/test_root5.py), and legacy replay of 40 probes and 14 cover slices passed. The new tests include a corrupted basis entry exceeding 64 bits. The modified witness fails strict column negativity even though its claimed bound and projected factors are unchanged.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python -B -m unittest python.erdos128_sdp.test_sdp
python -B -m unittest python.erdos128_sdp.test_root5
python -B -m python.erdos128_sdp.route_b_replay --union
python -B -m python.erdos128_sdp.route_b_root5_replay --footprint
python -B -m python.erdos128_sdp.route_b_root5_replay --stress fixedplus_point narrowplus_point narrowall_point peakall_point narrow_point thinall_point thinunion_point
python -B -m python.erdos128_sdp.route_b_root5_replay --challenge thinunion_point reach_upper --challenge fixed12_point fixedplus_upper
python -B -m python.erdos128_sdp.route_b_root5_replay --challenge peakall_point big290_upper --challenge grid295_point big295_upper
python -B -m python.erdos128_sdp.route_b_root5_replay --challenge without3_point fixedplus_upper
```

The following commands give the main discovery recipe. Use fresh evidence stems to keep local reruns separate. Numerical iterates can vary across builds. Only the archived integer replay is needed for verification.

```sh
P=python.erdos128_sdp
python -B -m $P.route_b_root5 hard .300 --seed fixpeak --reference peak_point9 \
  --k3 16 --k5 12 --d8 100 --d9 128 --rounds 6 --limit 6 --keep 3000 --target 34/1453 --pad .000007
python -B -m $P.route_b_root5 deep .300 --resume probe_tmp/hard_5.json.gz --same --advance \
  --k3 20 --k5 14 --scale 1024 --rounds 7 --limit 6 --keep 3000 --starts 12 --target 49/2103 --pad .000008 --refine
python -B -m $P.route_b_root5_recover ftrial=probe_tmp/deep_6.json.gz \
  --target 50/2151 --thin 2900 780 --grow 18 --powers 10 11 12
python -B -m $P.route_b_root5_point ftrial --target 15/646 --cushion 2e-12 --square --cap .377 --three
python -B -m $P.route_b_root5_point controltrial --omit3 ftrial --target 1/43 --cushion 2e-12 --square --cap .377 --three
python -B -m $P.route_b_root5_recover compacttrial=probe_tmp/deep_5.json.gz \
  --target 1/43 --thin 1400 480 --grow 10 --powers 9 10 11 12
python -B -m $P.route_b_root5 sliver .300,121/403 --resume probe_tmp/deep_6.json.gz \
  --same --advance --k3 20 --k5 14 --scale 1024 --rounds 1 --target 42/1805
python -B -m $P.route_b_root5_recover strial=probe_tmp/sliver_0.json.gz \
  --target 1/43 --grow 15 --thin 1600 520 --powers 9 10 11 12
python -B -m $P.route_b_root5_recover etrial=probe_tmp/sliver_0.json.gz \
  --target 1/43 --hi 49/163 --grow 31 --thin 3200 980 --powers 9 10 11 12
python -B -m $P.route_b_root5_recover rtrial=probe_tmp/sliver_0.json.gz \
  --target 1/43 --hi 301/1000 --grow 50 --thin 3294 1120 --powers 9 10 11 12
python -B -m $P.route_b_root5 tight .300,.305 --k3 16 --k5 12 --d8 100 --d9 128 \
  --rounds 6 --limit 6 --keep 3000 --target 58/2469 --pad .000007
python -B -m $P.route_b_root5_recover ntrial=probe_tmp/tight_5.json.gz \
  --target 5/214 --thin 2600 720 --grow 15 --powers 10 11 12
python -B -m $P.route_b_root5_point ntrial --target 59/2530 --cushion 4e-12 --square --cap .377 --three
python -B -m $P.route_b_root5_point atrial --screen ntrial --count 800 \
  --target 59/2530 --cushion 4e-12 --square --cap .377 --three
```
