# 第 148 轮　2026 年 12 月 12 日

研究目标仍是找到简单立方格零场、均匀最近邻三维 Ising 模型的解析解，或在明确的表示类别内给出不可解证明。**尚未得到全模型闭式解，也没有证明一切解析解不存在。** 本轮的三个结果可以分别审查。

## 一　固定 K 的距离母函数

最重要的阅读入口是 [Isotropic148.md](Isotropic148.md)。令 ε_n=σ_(0,0,n) σ_(1,0,n)，c_n=Cov(ε₀,εₙ)。本轮对每个 0<K<∞ 推得 G_K(z)=Σ c_n z^n 在 ℂ(z) 上微分超越的书面证明。临界点包含在这个范围内。变量是层距的生成变量 z。该结论不排除按温度 K 描述的闭式，也不排除借助超出该类的函数构造解。

证明的关键是把传递反过来。棋盘配置使所有反向路径同号。一条双侧分支路径就保证谱逆矩的对数至少按 m³ 增长，从而排除任何有限阶非零微分多项式。这个较短论证不靠体压强、临界指数或外部手稿。

* [Diagonal148](Diagonal148.md)、[RibFill148](RibFill148.lean)、[Witness148](Witness148.md) 给出反向传递的格点规则、路径及下界。
* [InverseLimit148](InverseLimit148.md)、[BoundaryJet148](BoundaryJet148.lean)、[KernelJet148](KernelJet148.lean) 把逆矩极限与负侧取样转成形式系数。
* [Growth148](Growth148.md)、[Minimal148](Minimal148.md)、[Isotropic148.lean](Isotropic148.lean)、[NoEquation148.lean](NoEquation148.lean) 汇合到 NoEquation148.separation。该定理不使用 native_decide。真实晶格满足其输入条件和从复微分方程到负侧取样有纸笔环节。逐项列在 [Isotropic148.md 第 5 节](Isotropic148.md)。

## 二　把同号的内部路径全部加回

[ThermoTail148](ThermoTail148.md) 推得更精细的 log ∫λ^(−2m)dν = (4/3)[2p(K)−log(2sinh(2K))]m³+O_K(m²)。p 是每点 log Z。这一部分可以独立复核，不是第一项结论的必要条件。

[Tile148](Tile148.md)、[ConeProduct148](ConeProduct148.lean) 给出任意增长截面的一步反演、矩阵平方和、迹下界。[ConeCheck148](ConeCheck148.md) 列出含环、无环及完整小截面的独立有理数验证。[ScalarCone148](ScalarCone148.md) 给出逐路径正权的全温度实轴收敛级数及截断夹界。每项不需要原来的无限体积主向量，但横向状态数仍增长，尚未压缩成固定规模的解析公式。

## 三　保留横纵耦合的正向传递

[PairMemory148](PairMemory148.md) 从中间切面证明固定横键 c_n/t^(2n) 的大层距系数多项式在相对 t^(2n+8) 阶首次漏掉 +24。六个星形各给 (−2)²。[Orders148](Orders148.md) 独立用 2418 个横向支撑的 259 个图型得到均温六阶与八阶，横四阶、横六阶保留 v=tanh K_z。[Excursion148](Excursion148.md) 与 [Momentum148](Momentum148.md) 对额外竖键和非零动量另行核对。

[BinaryBand148](BinaryBand148.md) 用二叉树求每次出现新通道的首项，证明 [w^h]c_n/u^n 仅含 u^(jn) 乘次数 ≤h−4j 的多项式，其中 w=tanh K_⊥、u=tanh² K_z。每个 j 首次出现于 h=4j。[MovingPole148](MovingPole148.md) 给出保留独立参数时的混合偏导数代数独立性论证。此结论不能直接代到 u=w²。正是为绕过这个困难，第一部分另从均温的真实传递出发。

## 复验与接续

Lean 4.8.0。23 个本轮模块、1 个旧轮依赖 LocalBond147.lean。运行 python Replay148.py 可从头编译，python Replay148.py --continue 先核对已有哈希再补编。环境沿用 Verify136.py 和 E:/Temp/ising147-analysis/lib 的本地 Mathlib 4.8 缓存。python Audit148.py 可独立核对源码与 [Checked148.json](Checked148.json)、[Verified148.log](Verified148.log) 的一致性。有限枚举的 Excursion148Table、Momentum148Loops、Orders148、StarLeak148 和旧依赖 LocalBond147 使用原生判定。python checkpoint.py 在 E 盘 checkpoints 内建立完整 ZIP 并对每个文件复核 SHA-256。

下一次最有价值的两件事是从实际层传递自动构造 Witness148.Board，消去尚存的物理接口假设，以及研究正权 (S,F) 递推在增长的内部区域是否能只保留有界数量的边界数据。在得到温度变量上的独立论证之前，不能由 G_K 对 z 的结论断言压强微分超越。
