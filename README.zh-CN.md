# Y₆₄ 交数表至少有两个不同构实现

[English](README.md) · [数学证明](docs/proof.md) · [复核说明](docs/verification.md)

**已经在 Lean 4 中证明，Y 在 N = 64 时的固定交数表有至少两个不同构的 1,024 点对称结合方案。** 顶点集取 `Fin 1024`，标签集取 `Fin 4`。非对角关系 1、2、3 分别对应距离 36、28、32，价数依次为 372、620、31。

问题见 Abdukhalikov、Bannai、Suda [预印本第 13 页 Remark (2)](https://arxiv.org/pdf/0802.1425#page=13)。交数取自[第 10 页的矩阵](https://arxiv.org/pdf/0802.1425#page=10)，另见 [2009 年正式版](https://doi.org/10.1016/j.jcta.2008.07.002)。本工程只证明这一张表的非唯一性。没有给出全部同构类数、任意奇数参数的推广、自同构群阶或其他方案的分类，也不主张优先权。

## 复现

使用 `lean-toolchain` 锁定的 Lean 4.24.0 和随附 Lake。在工程根目录运行以下命令。首次获取依赖需要 Git 和网络。

```bash
bash scripts/cache.sh
lake build
lake env lean Audit.lean
```

核心 Lean 证明不需要 Python。另有 `python3 scripts/check.py`，使用 Python 3.10 以上版本，运行上述构建和审计，并复算数据与全部有序点对的 33,554,432 个交数断言。保留的新日志可以用 `python3 scripts/check.py --record ../my-y64-logs` 写到尚不存在的目录。

## 验收入口

| 项目 | 文件或定理 |
|---|---|
| 直接存在性定理 | [`Y64.nonunique`](Y64/Conclusion.lean) |
| 具名见证及点数 | [`Y64.witnesses`](Y64/Conclusion.lean) |
| 分割、非空、对角、对称、交数和同构的定义 | [Scheme.lean](Y64/Scheme.lean) |
| 原始标记与二次函数、两处删位和距离 | [Origin.lean](Y64/Origin.lean) |
| 第 10 页 64 项参数对照 | [Parameters.lean](Y64/Parameters.lean) |
| 全部交数的计数证明 | [Intersections.lean](Y64/Intersections.lean) |
| 相同行、统一位移和四边奇偶性 | [Matching.lean](Y64/Matching.lean) 和 [Rectangle.lean](Y64/Rectangle.lean) |
| 公理输出 | [axioms.log](logs/axioms.log) |
| 第二套独立枚举 | [enumeration.log](logs/enumeration.log) |
| Lean4Lean 逐模块重放与声明清单 | [replay.log](logs/replay.log) 和 [inventory.log](logs/inventory.log) |

## 为什么不可能同构

把每个顶点记成一对五位向量 $(t,u)$。关系 0 和 3 的并恢复纤维。在纤维 $t$ 到纤维 $s$ 的异纤维块中，与第 $u$ 行相同的另一个行号恰为 $u+t+s$，加法为逐位异或。由此可知，任何保标签同构对各纤维内的位移都作用为同一个线性映射。它也按这个映射变换纤维编号的差。

分别在两个纤维中取两点，比较四条跨纤维边上标签 1 的个数奇偶性。第一份见证的奇偶性只由纤维编号的差、行步长和列步长决定。第二份见证取纤维对 $(0,1)$、$(2,3)$，两个起点的组内编号均为 0，步长为 2 与 16。第一组四条边的标签全为 2，第二组有一条为 1。两组的三个位移相同，奇偶性不同，故同构不可能存在。

完整交数来自另一条独立的证明。记 $K_{xy}=64-2d(x,y)$，对每个纤维做 Walsh 变换可得每块行和为 64，且 $K^2=1024K+2048J$。据此把关系矩阵的乘法还原为原题要求的中间点集合基数。核心证明的有限核验使用 `decide +kernel`。总定理的公理清单仅有 `propext`、`Classical.choice`、`Quot.sound`。

## 从空环境重放证明依赖

在构建后运行 `lake env lean --run scripts/KernelReplay.lean`，即可用 Lean 自带内核从信任级别为 0 的空环境重新检查。该程序从工程的 453 个逻辑常量出发，追踪证明依赖并保留原模块边界。[实际日志](logs/kernel-replay.log)显示，来自 234 个模块的 5,988 个常量全部通过，名称、类型和可读取的正文均一致。该程序不需要安装第二检查器。

在同一 Linux 工具链下，两次构建生成的 13 个本地模块逐字节相同。构建后可用 `sha256sum -c logs/compiled.log` 比对这组二进制指纹。源码包不含预编译模块。

## 第二检查器的边界

Lean4Lean 对本项目 13 个模块重放了 444 个声明单元。它跳过 Lean 为两个递归函数生成的运行时辅助定义。正式的 `bits` 和 `scan` 都经重放，声明清单确认工程内逻辑声明没有引用这两个辅助定义。复现脚本固定了检查器提交并记录对 Lean 4.24 导入接口和空环境重放入口的适配。检查器与 Lean 内核有共同实现来源，这一层提供附加核验。

[从空环境重放全部导入模块](logs/fresh.log)也已通过。连同 `Audit`，共涉及 2,532 个模块。按归纳族及商类型合并后为 197,477 个声明单元。Lean4Lean 报告 197,480 次调用，其中商类型初始化额外计入三次，详见[复核说明](docs/verification.md)。
