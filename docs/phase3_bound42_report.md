# Phase 3.3 · 全部顶点数的 1/42 上界

`Erdos128.erdos_128_constant_42 : Erdos128RationalBound 1 42` 已通过 Lean 内核回放。对任意有限无三角形图，存在至少 $\lfloor n/2\rfloor$ 个顶点的集合，诱导边数至多 $n^2/42$。原猜想的目标为 $n^2/50$。

## 证明入口

[Bound42.lean](../lean/Erdos128/Bound42.lean) 用 `adjacent` 拼接八个闭区间。相邻两段共享同一端点参数。下表用千分数表示有序边密度 $2e(G)/n^2$，Lean 直接比较 $2000e(G)$ 与端点乘 $n^2$，无需假设 $n>0$。每段的 410 列均严格为负，共 3,280 列。

| 定理 | 闭区间 | 量化分母 |
|---|---|---:|
| `slice_228` | [228, 280] | $10^6$ |
| `slice_280` | [280, 300] | $10^6$ |
| `slice_300` | [300, 310] | $10^7$ |
| `slice_310` | [310, 320] | $10^6$ |
| `slice_320` | [320, 330] | $10^7$ |
| `slice_330` | [330, 340] | $10^6$ |
| `slice_340` | [340, 350] | $10^6$ |
| `slice_350` | [350, 373] | $10^7$ |

`middle_bound_42` 取覆盖的开区间部分，不使用独立数和最大度的额外上限。原有归约移至 [Middle.lean](../lean/Erdos128/Middle.lean) 以避免循环导入。`middle_42` 用低、高密度定理补齐两端得到 `bound_42`，最后应用 `(rational_iff 1 42).mpr`。

总入口也导入 `Cert.Orbits` 和 `Cert.Five`。仅 228 段用到五根切分 `[5, 28, 1167, 56]`，量化权重为 68。`Five.transport` 独立核对全部 38 种六根图上的符号函数及重数。主证明直接检验变换后的六根行。

## 内核核对的三层计算

1. `Digits.lean` 的 `gather_at` 按字节并行提取 8 个顶点的根邻接掩码。在同一次自由点划分中，所有自同构复用这组掩码。`Lanes.lean` 的 `laneCheck` 核对置换表，`lanes_spec` 证明按 16 位槽并行求和无进位，且等于逐自同构计算。
2. `Trace.lean` 的 `verify` 逐项核对 Python 提示的槽位和 32 位记录。交换两侧旗标时也交换方向位。错配会写入越界位，非负计数无法抵消。`Read.lean` 的 `counted` 证明按重数求和对任意整数取值函数都等于原始总和，`counted_mass` 证明总重数可由模 65,535 取得。`Connect.lean` 的 `replay` 恢复原置换轨道和。共享层核对 988,416 条原始记录，每段只需计算 221,790 个加权项。其中四根项从 536,064 条减至 132,171 项。
3. `fastRow_eq` 和 `item6_eq` 分别证明自然数计算与原 Gram 行、带偏置的切分值一致，`estimate_ge` 保留向上截断的安全性。因子范围、矩阵及每列负性均在 Lean 中验证。Python 另用原稀疏张量交叉核对每列，Lean 构建无需运行 Python。

## 耗时与复核

Windows，Lean 4.35.0，单位为墙钟秒。优化前的数据以[原型实测](phase3_slice228.md)为基线。共享层和单段的构建计时使用独立目录，从已缓存的 `Erdos128.Basic` 及其依赖开始。部分构建和回放在同一台机器上并行运行。各次 `--fresh` 都包含依赖，不能相加。

| 范围 | 原型 | 本次 |
|---|---:|---:|
| `Shared` 构建 | 327.130 | 232.452 |
| `Slice228` 在 `Shared` 之上增量构建 | 120.821 | 67.232 |
| `Shared` 独立 `--fresh` | 1013.862 | 512.839 |
| `Slice228` 独立 `--fresh` | 1091.240 | 576.852 |
| 228 段九个数值模块顺序回放 | 100.577 | 33.436 |

最后一行用 `Kernel.Environment.replay` 在已加载通用证明的环境内计时，其中六个 `Checks228_*` 共 24.730 秒。

下列命令均以退出码 0 完成。Lake 命令在 `lean/` 下运行，其余在仓库根目录。完整构建仅复用外部依赖，设置 `LEAN_NUM_THREADS=8`，重编全部 112 个项目模块。验证脚本复用该构建。

| 命令 | 秒 | 结果 |
|---|---:|---|
| `python -B -m python.erdos128_sdp.export_lean --slices all` | 47.724 | 生成八段 |
| `python -B -m python.erdos128_sdp.export_lean --slices all --check` | 52.679 | 81 个文件逐字节一致（共享 9 个，每段 9 个） |
| `lake build Erdos128` | 442.318 | 8 段和总定理通过 |
| `lake env lean AuditAxioms.lean` | 7.481 | 11,088 条定理声明 |
| `lake env leanchecker --fresh Erdos128` | 780.246 | 总入口从空环境回放通过 |
| `pwsh -NoProfile -ExecutionPolicy Bypass -File scripts/verify_all.ps1 -IncludePythonChecks` | 11.517 | 全部通过，含 4 个小图样例 |

## TCB-0 与文件大小

[AuditAxioms.lean](../lean/AuditAxioms.lean) 按定义模块遍历 `Erdos128` 和 `Erdos128.*` 的所有定理，包括私有声明和自动生成的辅助定理。全库依赖均在白名单内。八段、`middle_bound_42`、`bound_42` 及总定理的公理列表相同。

```text
'Erdos128.erdos_128_constant_42' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- 113 个 Lean 文件（含入口与审计脚本）未检出禁用项。`Spec.lean` 未修改，LF SHA-256 为 `fb550b5856c543d1618fce456d52a43cee533425956dd095f823b68715a486ca`。
- 八个 `Data*.lean` 共 30,086,373 字节，最大的 Lean 文件为 `Data228.lean`，3,862,611 字节。六个 `Orbits0..5` 共 7,801,573 字节，单文件最大 1,351,989 字节。
