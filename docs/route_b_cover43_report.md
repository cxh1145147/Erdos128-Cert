# Route B · Closed integer cover at 1/43

**All 39 closed slices pass.** The [witnesses](../python/erdos128_sdp/evidence/cover43/) cover $221/1000 \le \rho \le 377/1000$ with exact adjacency at all 38 joins. Here $\rho=2e(G)/n^2$. Every one of the 54,652 host coefficients is strictly negative at $T=1/43$.

The weakest certificate covers [0.291–0.293](../python/erdos128_sdp/evidence/cover43/291_293.json.gz). Its largest coefficient is $-368221901253234207840$. The uniform upper bound and its exact margin are

$$
U=\frac{10987418263505010119701}{472459072839277547520000}
\le 0.023255809647,\qquad
\frac{1}{43}-U=\frac{87508562112372857}{20315740132088934543360000}
\approx 4.30743\cdot 10^{-9}.
$$

This is a solver-free Python certificate. [`middle_43`](../lean/Erdos128/Middle.lean) already combines `low_density_43`, `high_density_43` and `reduction_43` with a proof of `MiddleBound 1 43 221 377`. The cover uses neither cap in that premise. Formalizing this middle step remains open. The [kernel-checked result](phase4_bound5_211_report.md) stays at $5/211$.

## What was checked

[Replay](../python/erdos128_sdp/route_b_cover43_replay.py) rebuilds the flag tables and both density inequalities, then prices each [split](../python/erdos128_sdp/profile.py) at the upper endpoint. All stored scalar weights are positive integers. Each block contributes an integer Gram matrix $F^\top F$. [Band.verify](../python/erdos128_sdp/band.py) evaluates all 410 columns directly at order eight. At order nine it substitutes $9p_8=Pp_9$ and tests $9C_9+P^\top C_8$ on all 1,897 hosts. As $T$ decreases, the first column to reach zero determines the reported weak upper. The verifier checks that bound against $1/43$ as a fraction and compares the recomputed statistics to the file.

All interval labels below are in thousandths. The search used the [order-eight sparsifier](../python/erdos128_sdp/reduce8.py) and standard order-nine duals. For the central band, a local adaptation of [odd-root recovery](../python/erdos128_sdp/route_b_root5_recover.py) adjusted both endpoints and optimized factors in the full raw odd-root spaces. Pruning and Gauss–Newton corrections extended the 0.280 and 0.300 searches and a fresh solve on [315, 319]. The new [299, 301] proof covers the old [300, 301] interval with 560 factors versus [1,120](route_b_root5_probe.md). Smaller integer scales were accepted only after another exact check. No optimality of the tier boundaries is claimed.

## Footprint

The 39 gzip files occupy **4,526,601 bytes**. Entries and factor widths are measured after undoing the standard symmetry transforms. Odd-root factors for $r=1,3,5$ are stored directly in raw coordinates. Scalar rows count splits plus density multipliers. Widths are magnitude bits before any Lean denominator clearing.

| Tier | Closed ranges × 1000 | Slices | Columns | Factors | Raw entries | Rows | Splits | Bits F/S |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `order8` | [221, 265], [349, 377] | 13 | 5,330 | 3,230 | 194,114 | 1,565 | 1,337 | 36/54 |
| `order9_r7` | [265, 272], [328, 349] | 8 | 15,176 | 2,490 | 105,013 | 12,281 | 9,964 | 39/54 |
| `order9_odd` | [272, 328] | 18 | 34,146 | 8,340 | 682,466 | 43,750 | 39,536 | 43/61 |
| **Total** | **[221, 377]** | **39** | **54,652** | **14,060** | **981,593** | **57,596** | **50,837** | **43/61** |

## Slice ledger

Each interval is closed. Linked upper bounds round **up** to 12 places. Each link points to the witness with its exact fraction in `checked.bound`. Replay prints all fractions and signed column maxima.

| $1000\rho$ | Tier | Upper ↑ | Factors | Rows | Bits F/S |
|---|---|---:|---:|---:|---:|
| [221, 253] | `order8` | [0.023252401114](../python/erdos128_sdp/evidence/cover43/221_253.json.gz "Exact bound 3931815395956051417/169092876761088000000") | 346 | 37 | 32/41 |
| [253, 261] | `order8` | [0.023253995209](../python/erdos128_sdp/evidence/cover43/253_261.json.gz "Exact bound 636577097468232947/27374956077772800000") | 347 | 54 | 33/43 |
| [261, 264] | `order8` | [0.023255240275](../python/erdos128_sdp/evidence/cover43/261_264.json.gz "Exact bound 51195953954331229297/2201480326624320000000") | 330 | 79 | 33/47 |
| [264, 265] | `order8` | [0.023255614804](../python/erdos128_sdp/evidence/cover43/264_265.json.gz "Exact bound 36405193824912452761/1565436740042649600000") | 321 | 81 | 33/46 |
| [265, 270] | `order9_r7` | [0.023255734348](../python/erdos128_sdp/evidence/cover43/265_270.json.gz "Exact bound 332090608889524699877/14279945063374771200000") | 250 | 1130 | 37/49 |
| [270, 272] | `order9_r7` | [0.023255631800](../python/erdos128_sdp/evidence/cover43/270_272.json.gz "Exact bound 1430919621663616039279/61530025673827872000000") | 425 | 2090 | 39/54 |
| [272, 275] | `order9_odd` | [0.023255716799](../python/erdos128_sdp/evidence/cover43/272_275.json.gz "Exact bound 18933060072691249/814124984279040000") | 400 | 1891 | 34/46 |
| [275, 280] | `order9_odd` | [0.023255796407](../python/erdos128_sdp/evidence/cover43/275_280.json.gz "Exact bound 15954946208316787699/686063204592998400000") | 400 | 1895 | 39/56 |
| [280, 284] | `order9_odd` | [0.023255800748](../python/erdos128_sdp/evidence/cover43/280_284.json.gz "Exact bound 44306334594632019966443/1905173469448383974400000") | 400 | 1895 | 41/60 |
| [284, 287] | `order9_odd` | [0.023255802927](../python/erdos128_sdp/evidence/cover43/284_287.json.gz "Exact bound 1256130854258166237730859/54013652343263532211200000") | 400 | 1895 | 43/61 |
| [287, 289] | `order9_odd` | [0.023255807524](../python/erdos128_sdp/evidence/cover43/287_289.json.gz "Exact bound 2014667298466483151823383/86630717784864528230400000") | 400 | 1895 | 42/57 |
| [289, 291] | `order9_odd` | [0.023255800761](../python/erdos128_sdp/evidence/cover43/289_291.json.gz "Exact bound 6827312002497893918482819/293574582650764511308800000") | 400 | 1895 | 42/57 |
| [291, 293] | `order9_odd` | **[0.023255809647](../python/erdos128_sdp/evidence/cover43/291_293.json.gz "Exact bound 10987418263505010119701/472459072839277547520000")** | 560 | 3073 | 42/57 |
| [293, 295] | `order9_odd` | [0.023255803989](../python/erdos128_sdp/evidence/cover43/293_295.json.gz "Exact bound 2151553241700148743702157/92516829036938531205120000") | 560 | 3073 | 40/56 |
| [295, 297] | `order9_odd` | [0.023255801973](../python/erdos128_sdp/evidence/cover43/295_297.json.gz "Exact bound 25008074069180217861500377/1075347738964939010457600000") | 560 | 3073 | 42/59 |
| [297, 299] | `order9_odd` | [0.023255793859](../python/erdos128_sdp/evidence/cover43/297_299.json.gz "Exact bound 531740166291638116233757/22864846907582019993600000") | 560 | 3073 | 40/54 |
| [299, 301] | `order9_odd` | [0.023255771304](../python/erdos128_sdp/evidence/cover43/299_301.json.gz "Exact bound 6807877511753337248903/292739269875750678528000") | 560 | 3073 | 41/54 |
| [301, 304] | `order9_odd` | [0.023255795297](../python/erdos128_sdp/evidence/cover43/301_304.json.gz "Exact bound 92380235228448409141/3972353301631008000000") | 560 | 3073 | 39/53 |
| [304, 307] | `order9_odd` | [0.023255696724](../python/erdos128_sdp/evidence/cover43/304_307.json.gz "Exact bound 813422926720513437737/34977362166528768000000") | 560 | 3073 | 40/55 |
| [307, 310] | `order9_odd` | [0.023255803392](../python/erdos128_sdp/evidence/cover43/307_310.json.gz "Exact bound 10092746210276480658239/433988284144815009792000") | 560 | 3073 | 40/55 |
| [310, 312] | `order9_odd` | [0.023255804574](../python/erdos128_sdp/evidence/cover43/310_312.json.gz "Exact bound 204845554234623503691961/8808362384970932985600000") | 365 | 1950 | 40/57 |
| [312, 315] | `order9_odd` | [0.023255801896](../python/erdos128_sdp/evidence/cover43/312_315.json.gz "Exact bound 2385494549811407878238839/102576318828515724165120000") | 365 | 1950 | 40/57 |
| [315, 320] | `order9_odd` | [0.023255795232](../python/erdos128_sdp/evidence/cover43/315_320.json.gz "Exact bound 20869885565193899055427/897405801750963901440000") | 365 | 1950 | 38/54 |
| [320, 328] | `order9_odd` | [0.023255794163](../python/erdos128_sdp/evidence/cover43/320_328.json.gz "Exact bound 53452796135878752016319/2298472189898100370560000") | 365 | 1950 | 40/59 |
| [328, 330] | `order9_r7` | [0.023253509583](../python/erdos128_sdp/evidence/cover43/328_330.json.gz "Exact bound 4888676987637691/210233942118144000") | 355 | 2007 | 34/43 |
| [330, 333] | `order9_r7` | [0.023252819508](../python/erdos128_sdp/evidence/cover43/330_333.json.gz "Exact bound 1218434409501792277/52399426619868160000") | 295 | 1488 | 36/48 |
| [333, 337] | `order9_r7` | [0.023254861485](../python/erdos128_sdp/evidence/cover43/333_337.json.gz "Exact bound 407952311444278303441/17542667872675491840000") | 320 | 1520 | 38/49 |
| [337, 343] | `order9_r7` | [0.023254160009](../python/erdos128_sdp/evidence/cover43/337_343.json.gz "Exact bound 4880517642005290787167/209877184998073958400000") | 310 | 1540 | 37/47 |
| [343, 347] | `order9_r7` | [0.023255626357](../python/erdos128_sdp/evidence/cover43/343_347.json.gz "Exact bound 20509994171785716817/881936863686144000000") | 240 | 1087 | 39/51 |
| [347, 349] | `order9_r7` | [0.023251295817](../python/erdos128_sdp/evidence/cover43/347_349.json.gz "Exact bound 2005207816829073089/86240690954707968000") | 295 | 1419 | 36/45 |
| [349, 350] | `order8` | [0.023255736901](../python/erdos128_sdp/evidence/cover43/349_350.json.gz "Exact bound 51790062004541257/2226980044800000000") | 210 | 171 | 33/48 |
| [350, 351] | `order8` | [0.023255093714](../python/erdos128_sdp/evidence/cover43/350_351.json.gz "Exact bound 762346949145565379/32781934080000000000") | 205 | 163 | 36/54 |
| [351, 352] | `order8` | [0.023254495373](../python/erdos128_sdp/evidence/cover43/351_352.json.gz "Exact bound 19725615956384423/848249581002732000") | 208 | 147 | 32/44 |
| [352, 353] | `order8` | [0.023254041622](../python/erdos128_sdp/evidence/cover43/352_353.json.gz "Exact bound 34247165181611507843/1472740340738688000000") | 214 | 146 | 34/48 |
| [353, 355] | `order8` | [0.023254704110](../python/erdos128_sdp/evidence/cover43/353_355.json.gz "Exact bound 5823248009260998721/250411614859857920000") | 203 | 155 | 33/45 |
| [355, 357] | `order8` | [0.023253451400](../python/erdos128_sdp/evidence/cover43/355_357.json.gz "Exact bound 26080720180886142293/1121584909373644800000") | 205 | 152 | 35/48 |
| [357, 362] | `order8` | [0.023254696101](../python/erdos128_sdp/evidence/cover43/357_362.json.gz "Exact bound 93706211281861641311/4029560776760832000000") | 200 | 144 | 36/47 |
| [362, 367] | `order8` | [0.023252971773](../python/erdos128_sdp/evidence/cover43/362_367.json.gz "Exact bound 600371250999832157/25819119244800000000") | 224 | 125 | 35/48 |
| [367, 377] | `order8` | [0.023251172985](../python/erdos128_sdp/evidence/cover43/367_377.json.gz "Exact bound 21246818302873243/913795545600000000") | 217 | 111 | 35/46 |

## Lean 4 TCB-0 port

1. Reuse the order-eight proofs and generalize the [exporter](../python/erdos128_sdp/export_lean.py) to these endpoints and $1/43$. Prove the nine-vertex atlas, with-replacement deletion marginal and seven-root split transport once. Pilot [265, 270] before adding the odd families.
2. Share the [odd histograms](route_b_root5_probe.md) by root and host. The three extra families have 7,721,217 ordered nonzeros. Stream one block at a time. The 43-bit raw factors exceed the existing 40-bit packing limit. Measure widths again after clearing denominators and use exact wide products and sums.
3. Deduplicate the **50,837** split occurrences into **9,790** distinct stored choices (552 six-root and 9,238 seven-root tuples). Cache the endpoint-independent parts, then apply each slice's upper density and multiplier. Pilot [291, 293] with 2,800 splits and [284, 287] with the widest entries. A runner fit needs fresh kernel time and memory measurements.

## Reproduce

From the repository root with NumPy and SciPy, the nine existing tests, five [cover controls](../python/erdos128_sdp/test_cover43.py), and full replay passed. The verifier loads only the new evidence directory.

```sh
python -B -m unittest python.erdos128_sdp.test_sdp python.erdos128_sdp.test_root5
python -B -m unittest python.erdos128_sdp.test_cover43
python -B -m python.erdos128_sdp.route_b_cover43_replay
```
