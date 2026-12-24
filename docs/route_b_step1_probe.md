# Route B, Step 1 · Sparse-half SDP ceilings

**Recommendation — use order 8 at $5/211 = 0.02369668246\ldots$ for Step 2.**
Fourteen closed slices cover $[0.221,0.377]$ with **5,740 strictly negative integer columns**. This improves the $1/42$ constant by $1/211$ in relative terms, about 0.474%. The result here is a Python certificate. The repository's kernel-verified theorem remains $1/42$.

**None of the four requested thresholds clears the middle band in either tested relaxation.** At fixed $\rho=0.300$ both orders have exact rational feasible points above $1/43$. Narrowing the interval cannot remove a fixed-density obstruction. The conclusions concern finite pools of inequalities. A feasible point is a distribution in the relaxation, with no assertion that a graph realizes it.

| Hard case | Rational feasible floor ↓ | Clarabel zero estimate | Integer upper bound ↑ |
|---|---:|---:|---:|
| Order 8, 0.300 | 0.023582106 | 0.023584240 | 0.023586482 |
| Order 9, 0.300 | 0.023375534 | 0.023389112 | 0.023399800 |
| Order 9, [0.300, 0.305] | 0.023479317 | 0.023484434 | 0.023491009 |
| Order 9, [0.300, 0.310] | 0.023550306 | 0.023572935 | 0.023585385 |

The outer columns are exact enclosures rounded outwards. Each point satisfies every cut and block of the paired upper certificate, sometimes more. The brackets therefore apply to both nested finite systems. The middle column estimates a sign change. It has no rounding guarantee. No exhaustive separation over all fractional functions or all densities is claimed.

**Cross-check across densities.** Repricing every distinct archived split at each point's own upper density still leaves all four points above $1/43=0.0232558139\ldots$. The order-8 point passes 5,290 choices with unchanged floor. Adding 26,368 seven-root choices gives 31,658 rows for each order-9 point. The exact floors rounded down become **0.023365511** at 0.300, **0.023457196** on [0.300, 0.305] and **0.023492928** on [0.300, 0.310]. These weaker floors apply to the enlarged pools. Even the smallest exceeds $1/43$ by more than $1.09\times10^{-4}$.

## B1 · Order 8

Replaying the Round 2 point at $\rho=21089727121665819/70000000000000000$ reproduces **2 density and 202 split violations** on [0.300, 0.305]. Reoptimizing with all 176 symmetry blocks and the same 1,747 cuts gives **positive** $P,D=(5.951472,5.951481)\times10^{-5}$ at $1/43$. Six solves added 276 six-root rows. The final upper bound is 0.023698103.

The fixed-density survey and three further intervals used 2,362 pooled masks, four solves apiece and all 176 blocks (48 raw blocks, 410 columns). At 0.300 the $1/43$ solve gave $P,D=(3.286350,3.286365)\times10^{-4}$. The following rounds added 20, 18 and 8 cuts. The final 2,408 rows include 2,285 six-root choices. The exact bracket is only $4.38\times10^{-6}$ wide.

| Density or interval | Final cuts | Estimated zero | Verified upper ↑ |
|---|---:|---:|---:|
| 0.221 | 2,533 | 0.021671455 | 0.021678015 |
| 0.260 | 2,473 | 0.023124652 | 0.023127322 |
| 0.280 | 2,419 | 0.023452097 | 0.023454123 |
| 0.290 | 2,411 | 0.023541716 | 0.023549062 |
| **0.300** | 2,408 | **0.023584240** | **0.023586482** |
| 0.305 | 2,380 | 0.023577710 | 0.023579748 |
| 0.310 | 2,436 | 0.023550320 | 0.023552321 |
| 0.3125 | 2,449 | 0.023529594 | 0.023533398 |
| 0.320 | 2,458 | 0.023456313 | 0.023464056 |
| 0.340 | 2,532 | 0.023292648 | 0.023297303 |
| 0.360 | 2,531 | 0.022973239 | 0.023001135 |
| 0.377 | 2,567 | 0.022436468 | 0.022548788 |
| [0.295, 0.300] | 2,418 | 0.023679196 | 0.023681317 |
| [0.300, 0.302] | 2,413 | 0.023634984 | 0.023637164 |
| [0.300, 0.305] | 2,023 | 0.023694396 | 0.023698103 |
| [0.305, 0.310] | 2,423 | 0.023688849 | 0.023691559 |

The upper column uses a successful integer reconstruction, which can come from an earlier iteration when the final rounded dual fails. Both edges have ample slack at $1/43$.

**Stronger constraints.** The point in [tight8.json.gz](../python/erdos128_sdp/evidence/route_b/tight8.json.gz) has 410 positive integer weights, satisfies all 38 density equations at exactly $3/10$, and passes all 48 raw PSD tests. It also passes 431 degree rows and 1,471 independent-set rows with cap $377/1000$, conditioned on seven sampled positions. The independent set consists of vertices adjacent to at least two of three specified roots. Any two such vertices share a neighbor. Neither these caps nor the expanded fractional pool closes the gap. The experiment does not cover every independent set or a new three-free-vertex lemma.

## B2 · Order 9

The system keeps 410 lower and 1,897 upper variables with $9p_8=\mathrm{proj}\,p_9$. The 107 seven-root tables pass the built-in $40320\,\mathrm{proj}$ check. The density prefix has 290 inequalities on an interval, or 145 equalities at a point, in addition to 410 marginal equations.

**Exact threshold decisions.** U means a verified upper bound strictly below the column threshold. P means a rational point meeting or exceeding it. For P, the table rounds down the smallest exact $A/B$ over the point's pool. Each such point passes all 48 raw order-8 and 398 split order-9 PSD checks. The archived replay matches the upper rows to the point and compares rationals at each threshold. At 0.340 it also rescales the proof directly to $23/1000$.

| Density | Point floor ↓ | Estimated zero | Verified upper ↑ | 1/43 | 23/1000 | 1/44 | 1/45 |
|---|---:|---:|---:|:---:|:---:|:---:|:---:|
| 0.215 | — | 0.021349181 | 0.021365197 | U | U | U | U |
| 0.280 | 0.023260800 | 0.023335264 | 0.023344261 | P | P | P | P |
| 0.300 | 0.023375534 | 0.023389112 | 0.023399800 | P | P | P | P |
| 0.305 | 0.023259381 | 0.023390634 | 0.023405479 | P | P | P | P |
| 0.3125 | 0.023256731 | 0.023325869 | 0.023350026 | P | P | P | P |
| 0.340 | 0.022733631 | 0.022982801 | 0.022999833 | U | U | P | P |
| 0.381 | — | 0.022053043 | 0.022072272 | U | U | U | U |
| [0.300, 0.305] | 0.023479317 | 0.023484434 | 0.023491009 | P | P | P | P |
| [0.300, 0.310] | 0.023550306 | 0.023572935 | 0.023585385 | P | P | P | P |

The two highest sampled fixed estimates differ by just $1.52\times10^{-6}$ between 0.300 and 0.305. Their exact brackets overlap. The wider interval raises the estimate by about $8.85\times10^{-5}$. The true worst density is unresolved.

**Cut generation.** Multi-start coordinate descent alternates box-constrained sign updates with tangent updates, rounds signs to tenths and rescores the actual rational tangent. Both root sizes are separated against their own marginals. At [0.300, 0.305] the initial seven solves grew 131 lower cuts and zero upper cuts to 422 and 1,758. A later five-solve run with larger cones added 57 six-root and 1,054 seven-root cuts, reaching 0.023501368 numerically. Screening by the previous primal and retaining high-weight dual rows reduced solve cost. In the full-block run the last two separation passes added 427 and 386 seven-root rows. The final active pool contained only seven-root cuts. Other runs retained both sizes. The mixed [narrow_point9](../python/erdos128_sdp/evidence/route_b/narrow_point9.json.gz) independently passes 3,145 lower and 9,895 upper cuts with minimum ratio above 0.02345126.

### Direct Clarabel results

For fixed $T=p/q$ the objective maximizes the common slack of the rows $(qA_i-pB_i)x/d_i$ with positive scales. The original scale is the largest absolute coefficient. The later runs use $d_i=\max(10^{-4}\|\mathrm{row}_i\|_\infty,qB_i x_{\rm ref})$. Scales are undone before recovery. $P,D$ are primal and dual **slacks**, not values of $\beta$. A local zero estimate uses $T+P/\sum_i y_i qB_i x/d_i$ with the cost-row multipliers $y_i$. Screening, a changed active set or a small root mass can move that estimate.

The first four rows use the same 574 blocks and 2,786 cuts on [0.300, 0.305]. The last three are near-zero solves. All seven returned **AlmostSolved**. No solver status is accepted as a proof.

| Run | T | P | D | Iterations | Solve s |
|---|---:|---:|---:|---:|---:|
| direct43 | 1/43 | +2.28654510e−4 | +2.28654660e−4 | 29 | 47.24 |
| direct23 | 23/1000 | +4.84706809e−4 | +4.84707234e−4 | 28 | 53.82 |
| direct44 | 1/44 | +7.57848150e−4 | +7.57848606e−4 | 28 | 53.58 |
| direct45 | 1/45 | +1.26411537e−3 | +1.26411559e−3 | 28 | 53.47 |
| fixpeak, 0.300 | 34/1453 | −1.07501054e−5 | −1.07478721e−5 | 26 | 44.61 |
| best9, [0.300, 0.305] | 58/2469 | −6.85841228e−6 | −6.85749607e−6 | 28 | 89.01 |
| wstrong9, [0.300, 0.310] | 68/2883 | −1.36120027e−5 | −1.36113800e−5 | 28 | 59.18 |

The near-zero full-block narrow solve reported residuals $1.72\times10^{-7}$ primal and $9.37\times10^{-11}$ dual. One earlier negative dual at $30/1277$ failed strict integer negativity. It was discarded.

### Exact interval certificates

The four requested constants are below the rational floors on **both** intervals. The strongest certified values obtained here are intermediate improvements. The checker rebuilds the integer Gram sums and scalar rows, then substitutes the marginal and requires $\max_j C_j<0$ on all **1,897** hosts. The integer margin depends on the proof scale.

| Evidence file stem | Verified upper ↑ | Blocks | Factors | Scalar rows | $ -\max_j C_j $ |
|---|---:|---:|---:|---:|---:|
| best9_cert | 0.023491009 | 574 | 5,973 | 3,076 | 875323720431966692562721920 |
| best9_trim | 0.023491150 | 188 | 394 | 2,762 | 18498646661941000638432 |
| wstrong9_cert | 0.023585385 | 560 | 5,392 | 3,215 | 4248762579989957730691872000 |
| wstrong9_trim | 0.023585721 | 195 | 384 | 2,327 | 87086830768954044909624 |

The exact narrow bound is $22225452423384113748276949/946125927043931754086400000$. The original proofs use $D=10^{13}$, the trimmed proofs $10^{11}$. Trimming greedily removes small contributions, requantizes, then reruns the integer checker. The trimmed narrow proof still uses 2,731 split rows and 31 density rows.

## Resource measurements and Step 2

The sandbox denied WSL access. Measurements use Windows Python 3.14.7, NumPy 2.5.4, SciPy 1.18.1, psutil 7.2.2 and Clarabel 0.11.1 with one faer thread and single-threaded BLAS. Some probes ran concurrently. Times include solver construction and solution, excluding separation, matrix assembly and integer recovery.

| Block selection | 8 + 9 blocks | PSD triangle entries | Representative solve |
|---|---:|---:|---|
| select(38,20) | 172 + 235 | 23,137 | 0.305, 166.5 s for four solves |
| select(38,30) | 172 + 280 | 37,565 | Dimensions only |
| select(58,48) | 176 + 286 | 46,044 | Narrow interval, 399.0 s for five |
| Dimensions ≤28, ≤32, no raw-size filter | 167 + 388 | 44,364 | 0.305, 209.4 s for four |
| All, maximum dimensions 58 and 54 | 176 + 398 | 59,887 | Narrow interval, 270.7 s for three |

The default selector skips seven-roots with more than 48 patterns even at a large dimension limit. The 0.215 row uses the first selection, 0.280, 0.305, 0.3125, 0.340 and 0.381 the fourth, and 0.300 and the narrow interval the last. The wide interval uses limits 38 and 32 without the raw-size filter.

In direct43, Nine initialization took 10.19 s and peaked at 351 MiB. Building the entire Band took 18.16 s including Nine. Peak process working set reached 1.74 GiB for the solve, or 1.63 s per interior-point iteration. The three best9 solves averaged 3.34 s per iteration under concurrent load and peaked at 1.77 GiB. These are Python search measurements.

### A complete intermediate cover

Use the outer reductions for $1/43$, weakening their conclusion to $5/211$ by monotonicity. The 14 interior certificates use only six-root splits, density rows and raw order-8 Gram blocks. Their endpoints in thousandths are

~~~text
221 270 285 292 297 301 305 310 315 322 330 340 352 370 377
~~~

All 14 pass independently, with **516 block occurrences, 3,676 factors and 1,793 scalar rows**. The weakest exact bound is on [0.305, 0.310], at most **0.023696230319**, leaving $4.52145\times10^{-7}$ to $5/211$. Quantizing to powers of ten and rechecking works at $10^6$ for two slices, $10^7$ for eleven and $10^8$ for [0.297, 0.301]. Clearing the remaining scalar denominators as in the exporter needs at most 39 magnitude bits per factor entry, within its current 40-bit limit.

**7.7 GB runner assessment.** The [existing replay measurements](phase3_bound42_report.md) provide timings and file sizes. No new Lean build or peak-RSS measurement was made. The following are workload estimates.

* **Order 8.** The same 988,416 raw events and 221,790 weighted records are reusable. At 128 bits per Gram or factor entry, the largest slice needs about 1.83 MiB of packed numeric payload versus 1.80 MiB before. Across all slices it is 24.44 MiB versus 13.99 MiB. A linear estimate from the earlier 512.8 s shared replay plus 33.4 s per slice gives about 981 s on the earlier machine, before allowing for the larger cut lists. Start with serial slice checks, especially [0.297, 0.301] and [0.305, 0.310]. Generalize the hard-coded numerator and denominator in the exporter and kernel arithmetic. Measure the full fresh replay before promising a runner fit.
* **Order 9.** Retaining both layers adds 1,775,160 raw events, 134,741 weighted records and 12,152 nonzero projection entries. Raw Gram tables grow from 98,068 to 294,903 entries. With 16,637 lifted factor entries the trimmed narrow proof needs about 4.75 MiB of packed Gram and factor payload at the same nominal slot width. Its factors already reach 43 bits and multiplicity reaches 181,440, above the existing 16-bit field. Straight evaluation would visit about 3.01 million split terms in that one slice versus 61,519 on average in the new order-8 cover. The payload excludes kernel terms, declarations, allocations and concurrent jobs. Order 9 needs new packing, projection proofs and cut compression before its runner cost can be judged.

### If the target must be 1/43

Test new inequalities against [peak_point9](../python/erdos128_sdp/evidence/route_b/peak_point9.json.gz) and [plus5](../python/erdos128_sdp/evidence/route_b/plus5.json.gz) before starting an order-9 port. One concrete lead is the five-root family in [root5.py](../python/erdos128_sdp/root5.py), with two fresh vertices **per flag**. These larger PSD matrices lie outside the standard Band pool.

On the 105-dimensional block with root mask 126, a single integer square with 24 nonzero entries in $[-3,3]$ rejects nine archived order-9 points, including all three hard cases in the first table. This sign check is exact. A fresh solve with that square, all 574 standard blocks and 16,024 split rows produced a new rational point on [0.300, 0.305]. Its minimum ratio is above **0.02326811** and the added square evaluates to $1508361359948417/3779999999999999100360>0$. One square is insufficient. Iterating five-root PSD separation is an experiment for a future search.

## Reproduction

[Archived evidence](../python/erdos128_sdp/evidence/route_b/) contains compressed JSON. Files with **cert** contain exact upper witnesses, **nums** exact primal weights, and **history** numerical diagnostics. The archive keeps final pools and selected proofs. A run's last successful proof can precede the last floating solve. The point checker snaps density equations during search, then proves PSD by integer lower Schur complements. For forced kernels it checks $MK=0$ and positive definiteness of $M+dKK^\top$ for positive integer mass $d$. All matrix and scalar checks are recomputed from the stored integers.

The B1 rows use the **b1_** density stems and **wide8**. The B2 rows use **b2_215**, **fixpeak**, **s9_** density stems, **best9** and **wstrong9**. The matched point names are in the replay script's GRID. The solver-free run checked **27 upper proofs, 13 points and 14 cover slices**. The original Round 2 replay and six existing unit tests also passed. Run from the repository root. The last command performs an optional numerical check using the archived final pool.

~~~powershell
python -B -m python.erdos128_sdp.route_b_replay --union
python -B -m unittest python.erdos128_sdp.test_sdp
python -B -m python.erdos128_sdp.route_b rerun43 9 .300,.305 --seed best9 --reference best9 --d8 58 --d9 128 --full9 --target 1/43 --rounds 1
~~~

[Search](../python/erdos128_sdp/route_b.py) stores the run options and row counts. [Point recovery](../python/erdos128_sdp/route_b_point.py), [interval trimming](../python/erdos128_sdp/route_b_trim.py), [cover generation](../python/erdos128_sdp/route_b_cover.py) and [integer replay](../python/erdos128_sdp/route_b_replay.py) are separate. All work is relative to base **a4a426f**. No Lean files were generated or edited.
