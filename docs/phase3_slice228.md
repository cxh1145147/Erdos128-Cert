# Phase 3 · 第 228 段的 Lean 4 验证

> 本文保留单段原型及其计时基线。当前八段证明、验证命令及审计结果见 [Phase 3.3 报告](phase3_bound42_report.md)。原型的 `AuditPrototype.lean` 已并入 `AuditAxioms.lean`。

`Erdos128.slice_228` 在闭区间 $228n^2\le 2000e(G)\le280n^2$ 证明 `Good G 1 42`。主入口仍是 Phase 1 的 `Erdos128.lean`。本次只纳入第一段，尚未拼接八段。

## 复核

从仓库根目录运行。首条命令只比较生成文件的字节内容。删去 `--check` 可重新生成。Lean 构建只读仓库中的 Lean 文件，无需安装 Python 依赖。

```bash
python -B -m python.erdos128_sdp.export_lean --slices 228 --check
cd lean
lake build Erdos128.Cert.Shared
lake build Erdos128.Cert.Slice228
lake build Erdos128.Cert.Orbits Erdos128.Cert.Five
lake env lean AuditPrototype.lean
lake env leanchecker --fresh Erdos128.Cert.Shared
lake env leanchecker --fresh Erdos128.Cert.Slice228
lake env leanchecker --fresh Erdos128.Cert.Orbits
lake env leanchecker --fresh Erdos128.Cert.Five
lake build Erdos128
```

`AuditPrototype.lean` 检查入口类型和所有导入的 `Erdos128.Cert` 模块中 4,644 条定理声明的公理依赖。单段结果为

```text
'Erdos128.slice_228' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 建议的审计顺序

1. 从 `Cert/Finish.lean` 的 `finish` 开始。若顶点类型为空，零函数直接给出分数解。其余情况假设结论失败，由 `FractionalGood.good` 排除分数解。此时有放回取样的轨道和非负，但每个拉回图的轨道和严格为负。
2. `Split.lean` 的 `split_nonneg` 允许任意 $s:V\to[-1,1]\cap\mathbb Q$ 和正有理参数 $t$。记 $S$ 为 $s$ 的均值。若 $S\ge0$，使用 $1+s$。若 $S<0$，将 $1+s-2S$ 与 $1-s$ 的二次型按 $1,-S$ 加权。两支的余项均由 $(qH-8p)(t-|S|)^2/t\ge0$ 控制。`Values.lean` 将整数切分和密度行化到这些不等式，把每个 Gram 因子对两组自由点的双重和写成平方。
3. `Sampling.lean` 通过函数空间等价重排有放回的样本。允许顶点和根重复。`Classification.lean` 与 `Reps.lean` 从零阶开始，逐阶检查每个独立邻集扩展的置换及邻接关系。`Orbits.lean` 另给出 `classify_comap`、`rep8_free` 和带 $1/8!$ 的 `average` 接口。主证明直接使用等价的未归一化求和式。
4. `Tiles.lean`、`Roots.lean`、`Sound.lean` 按两个无序自由点集划分置换，核对根的标准排列与自同构列表，再恢复两个方向及 $(k!)^2$ 的重数，$k=(8-r)/2$。`Trace.lean` 在内核中重建每一条 32 位记录。`Orbits0` 至 `Orbits5` 分摊 410 列的验证工作，可供全部分片复用。
5. `Packed.lean` 的 `row_spec` 证明按 $2^{128}$ 进制计算的 Gram 行逐项正确，包含因子范围和进位检查。`Data228` 给出因子和候选矩阵，`Block.ok` 用因子重新计算所有行。`Read`、`Connect` 与 `Accum` 证明解码、轨道和及整数累加之间的关系。六根项转成自然数时可能向上截断，`estimate_ge` 证明截断只能使被检验的和变大。这是整数上界，不涉及浮点舍入。`Checks228_0` 至 `Checks228_5` 逐列验证这个上界严格小于零，`Slice228` 用相邻区间拼合覆盖证明。

## 与原证书的对应

`export_lean.py` 将 SOS 因子按 $D=10^6$、标量按 $D^2$ 重新量化，使用整数比值就近取整，平局取偶数。保留 46 个 SOS 块、362 个因子和 40 条非零标量行。独立的稀疏矩阵重放与从记录重建的整数列和逐列相等，最大值为 $-39420963381300480$。这个数使用原证书重放程序的量纲。

五根行 `[5, 28, 1167, 56]` 使用一个额外位置，枚举前五根诱导图为 28 的全部六根排列，并按自同构重数折算权重。`Five.transport` 独立核对全部 38 种六根图上、所有允许邻集的符号函数及重数。主证明直接验证折算后的行，故不依赖导出器是否忠实重现旧证书。

`--slices all` 已在临时目录生成 80 个文件，全部 3,280 列的 Python 整数核对通过。仅 228 做了 Lean 证明和回放。

## 性能

Windows，Lean 4.35.0，单位为墙钟秒。另用只更改 `buildDir` 的 Lake 配置测量构建，从已缓存的 `Erdos128.Basic` 和依赖开始，未复用 Phase 3 编译产物。各次独立回放与构建有时间重叠，耗时受同机负载影响。

| 测量目标 | Lake 构建 | 独立 `--fresh` |
|---|---:|---:|
| `Erdos128.Cert.Shared` | 327.130 | 1013.862 |
| `Erdos128.Cert.Slice228` | 120.821 增量 | 1091.240 |
| `Erdos128.Cert.Five` 单独审计 | 25.273 增量 | 230.642 |

共享层包括数学证明、分类和轨道记录。首段增量还包括可复用的读表和收尾证明。构建前两项目标合计 447.951 秒。每次 `--fresh` 都从空环境开始，单段完整回放已包含共享层。回放耗时不能相加。单独检查图论接口 `Erdos128.Cert.Orbits` 的 `--fresh` 用时 153.463 秒。

在已加载 `Shared` 和 `Finish` 的 Lean 环境中，用 `Kernel.Environment.replay` 顺序重放 228 的九个数值模块，共用 100.577 秒。此项用于估算重复开销，完整验证仍以 `--fresh` 为准。

以本机相同负载估算，八段逐段构建约 22 分钟（$327.130+8\times120.821$ 秒，重复计入少量通用模块）。从一个总入口完整回放约 30 分钟（$1091.240+7\times100.577$ 秒）。分片间切分次数不同，实际并发度和 CI 平台都会影响结果。当前版本未达到 10 到 15 分钟的目标。

取列号 $4,14,\ldots,404$，分别用 `decide +kernel` 测试 41 列，按 Lean 进程内部单调时钟计时。各列的测量包含命题展开，供定位开销使用。

| 根数 | 根排列验证 | 重建记录 | 数值估算 |
|---:|---:|---:|---:|
| 0 | 0.307 | 1.090 | 0.327 |
| 2 | 4.173 | 13.217 | 1.353 |
| 4 | 7.035 | 29.025 | 3.457 |
| 6 | 1.834 | 9.456 | 4.081 |

四根项占 988,416 条记录中的 536,064 条。建议先把每个自由点到根集的邻接掩码算一次，再通过内核验证的置换表批量处理自同构。每列内按根图、边位及无序旗标对聚合，四种根数合计可缩到 221,790 个加权项。这个计数是离线统计，采用时还需在 Lean 中证明聚合保留重数。八段应共用一个总入口回放，避免重复验证共享层。
