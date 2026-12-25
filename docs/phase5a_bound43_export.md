# Phase 5A · Closed cover for 1/43

[Bound43.lean](../lean/Erdos128/Bound43.lean) combines 39 closed intervals at matching endpoints and applies `middle_43`. The default library entry point still uses the existing 5/211 result. **Full Linux compilation, fresh replay and [audit](../lean/AuditBound43.lean) remain pending.**

## Reproduction

From the repository root, run `python -B -m python.erdos128_sdp.export_lean9 --all` to regenerate, or append `--check` to compare the bytes without writing. Omitting `--all` selects the two pilot slices.

The export and byte check verified all 54,652 final strict inequalities across the [archives](../python/erdos128_sdp/evidence/cover43). Each of the 13 order-eight slices checks 410 hosts. Each of the 26 order-nine slices checks its 410 marginal values, the deletion multiplicities and the projected scores for 1,897 hosts. The exporter produced **395 Lean files totaling 656,873,992 bytes**, including 329 slice-specific modules, 63 shared modules, the pilot and bound entry points and the bound audit.

From the Linux checkout's `lean/` directory, run the [staged runner](../scripts/build_bound43_linux.sh) with the pinned Lean toolchain, cached Mathlib and GNU time.

```bash
bash ../scripts/build_bound43_linux.sh
```

The runner uses three workers by default. Set `BOUND43_JOBS=2` for smaller batches or pass `--plan` for a dry run. Logs under `.lake/bound43-logs/` include elapsed time and GNU time's maximum RSS for each invocation. The RSS figure measures the largest single process. The last two stages run `lake env leanchecker --fresh Erdos128.Bound43` and `lake env lean AuditBound43.lean`.

## Windows smoke checks

Lean 4.35.0 with `LEAN_NUM_THREADS=2` built `O8Slice221`, `O8Slice350`, `Checks270`, `Checks280`, `Slice270`, `Slice280` and `Pilot43`. The corrected layouts compiled without warnings. The [pilot audit](../lean/AuditPilot43.lean) checked 48,043 declarations in 126 modules. All six compiled slice theorems depended on exactly `[propext, Classical.choice, Quot.sound]`.

The stitching proof and audit body passed a separate conditional test with those six proofs and 33 explicit hypotheses matching the remaining slice signatures. All four negative controls passed. The temporary test module is excluded from the export. Full verification still requires the Linux run above.

## Integer widths

Widths count magnitude bits after multiplying factors by the displayed scale and scalar multipliers by its square. **Rows** gives the maximum number of factors per block. **Offset** bounds both unsigned seven-root parts with the edge present and both translated levels replaced by 32. **Matrix** and **Slot** give the maximum widths across the odd roots. The largest translated level was 20 and the factor count limit is 256.

[Packed](../lean/Erdos128/Cert/Packed.lean) subtracts a bias of $2^{40}$ from a digit strictly below $2^{41}$. The signed interval is $[-2^{40},2^{40})$. The exporter enforces $|x|<2^{40}$ and the peak at 280–284 is 726,929,846,120. [Wide](../lean/Erdos128/Cert9/Wide.lean) uses a factor bias of $2^{48}$. Scalar multipliers are unbounded naturals. [Matrix](../lean/Erdos128/Cert9/Matrix.lean) requires both unsigned parts below $2^{110}$, and the slot table uses a bias of $2^{126}$.

| Band × 1000 | Tier | Scale | Even | Odd | Scalar | Rows | Offset | Matrix | Slot |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| [221–253](../lean/Erdos128/Cert9/O8Slice221.lean) | `order8` | 1 | 32 | — | 52 | 39 | — | — | — |
| [253–261](../lean/Erdos128/Cert9/O8Slice253.lean) | `order8` | 1 | 33 | — | 52 | 41 | — | — | — |
| [261–264](../lean/Erdos128/Cert9/O8Slice261.lean) | `order8` | 1 | 33 | — | 54 | 42 | — | — | — |
| [264–265](../lean/Erdos128/Cert9/O8Slice264.lean) | `order8` | 2 | 34 | — | 55 | 43 | — | — | — |
| [265–270](../lean/Erdos128/Cert9/Slice265.lean) | `order9_r7` | 5 | 35 | 39 | 62 | 11 | 80 | 77 | 79 |
| [270–272](../lean/Erdos128/Cert9/Slice270.lean) | `order9_r7` | 10 | 39 | 42 | 69 | 14 | 87 | 85 | 86 |
| [272–275](../lean/Erdos128/Cert9/Slice272.lean) | `order9_odd` | 10 | 34 | 38 | 60 | 15 | 79 | 76 | 77 |
| [275–280](../lean/Erdos128/Cert9/Slice275.lean) | `order9_odd` | 10 | 39 | 42 | 69 | 15 | 88 | 85 | 86 |
| [280–284](../lean/Erdos128/Cert9/Slice280.lean) | `order9_odd` | 10 | 40 | 44 | 73 | 15 | 92 | 89 | 90 |
| [284–287](../lean/Erdos128/Cert9/Slice284.lean) | `order9_odd` | 1 | 37 | 43 | 71 | 15 | 90 | 88 | 88 |
| [287–289](../lean/Erdos128/Cert9/Slice287.lean) | `order9_odd` | 1 | 36 | 42 | 68 | 15 | 88 | 86 | 86 |
| [289–291](../lean/Erdos128/Cert9/Slice289.lean) | `order9_odd` | 1 | 35 | 42 | 68 | 15 | 88 | 86 | 87 |
| [291–293](../lean/Erdos128/Cert9/Slice291.lean) | `order9_odd` | 1 | 34 | 42 | 71 | 23 | 88 | 86 | 87 |
| [293–295](../lean/Erdos128/Cert9/Slice293.lean) | `order9_odd` | 5 | 35 | 43 | 73 | 23 | 90 | 88 | 89 |
| [295–297](../lean/Erdos128/Cert9/Slice295.lean) | `order9_odd` | 5 | 37 | 44 | 76 | 23 | 93 | 90 | 91 |
| [297–299](../lean/Erdos128/Cert9/Slice297.lean) | `order9_odd` | 1 | 34 | 40 | 68 | 23 | 85 | 83 | 84 |
| [299–301](../lean/Erdos128/Cert9/Slice299.lean) | `order9_odd` | 1 | 34 | 41 | 68 | 23 | 85 | 83 | 84 |
| [301–304](../lean/Erdos128/Cert9/Slice301.lean) | `order9_odd` | 2 | 33 | 40 | 66 | 23 | 83 | 81 | 82 |
| [304–307](../lean/Erdos128/Cert9/Slice304.lean) | `order9_odd` | 2 | 34 | 41 | 67 | 23 | 85 | 83 | 84 |
| [307–310](../lean/Erdos128/Cert9/Slice307.lean) | `order9_odd` | 5 | 35 | 42 | 70 | 23 | 88 | 85 | 86 |
| [310–312](../lean/Erdos128/Cert9/Slice310.lean) | `order9_odd` | 10 | 39 | 44 | 75 | 12 | 91 | 89 | 90 |
| [312–315](../lean/Erdos128/Cert9/Slice312.lean) | `order9_odd` | 10 | 39 | 44 | 75 | 12 | 91 | 89 | 90 |
| [315–320](../lean/Erdos128/Cert9/Slice315.lean) | `order9_odd` | 10 | 37 | 42 | 71 | 12 | 87 | 84 | 86 |
| [320–328](../lean/Erdos128/Cert9/Slice320.lean) | `order9_odd` | 10 | 39 | 44 | 75 | 12 | 91 | 88 | 90 |
| [328–330](../lean/Erdos128/Cert9/Slice328.lean) | `order9_r7` | 10 | 34 | 37 | 62 | 16 | 77 | 75 | 76 |
| [330–333](../lean/Erdos128/Cert9/Slice330.lean) | `order9_r7` | 5 | 35 | 38 | 64 | 11 | 80 | 78 | 79 |
| [333–337](../lean/Erdos128/Cert9/Slice333.lean) | `order9_r7` | 1 | 35 | 38 | 64 | 17 | 80 | 78 | 79 |
| [337–343](../lean/Erdos128/Cert9/Slice337.lean) | `order9_r7` | 1 | 34 | 37 | 62 | 17 | 77 | 75 | 76 |
| [343–347](../lean/Erdos128/Cert9/Slice343.lean) | `order9_r7` | 1 | 35 | 39 | 65 | 13 | 81 | 79 | 80 |
| [347–349](../lean/Erdos128/Cert9/Slice347.lean) | `order9_r7` | 1 | 32 | 36 | 59 | 17 | 75 | 73 | 74 |
| [349–350](../lean/Erdos128/Cert9/O8Slice349.lean) | `order8` | 5 | 35 | — | 59 | 25 | — | — | — |
| [350–351](../lean/Erdos128/Cert9/O8Slice350.lean) | `order8` | 5 | 38 | — | 65 | 28 | — | — | — |
| [351–352](../lean/Erdos128/Cert9/O8Slice351.lean) | `order8` | 1 | 32 | — | 53 | 26 | — | — | — |
| [352–353](../lean/Erdos128/Cert9/O8Slice352.lean) | `order8` | 2 | 35 | — | 59 | 28 | — | — | — |
| [353–355](../lean/Erdos128/Cert9/O8Slice353.lean) | `order8` | 1 | 33 | — | 55 | 26 | — | — | — |
| [355–357](../lean/Erdos128/Cert9/O8Slice355.lean) | `order8` | 5 | 37 | — | 61 | 28 | — | — | — |
| [357–362](../lean/Erdos128/Cert9/O8Slice357.lean) | `order8` | 1 | 36 | — | 58 | 27 | — | — | — |
| [362–367](../lean/Erdos128/Cert9/O8Slice362.lean) | `order8` | 1 | 35 | — | 58 | 34 | — | — | — |
| [367–377](../lean/Erdos128/Cert9/O8Slice367.lean) | `order8` | 1 | 35 | — | 56 | 33 | — | — | — |
