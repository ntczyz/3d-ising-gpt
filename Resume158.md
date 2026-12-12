# 第158轮　主态所在的守恒块与单块恢复

接续[第 157 轮](Resume157.md)。目标仍为三维简单立方零场最近邻 Ising 模型解析解。

## 双行的严格结果

宽度为 2 的单边横图，$K>0,t=\tanh K$。中心行两自旋积为 $b$。参见 [Flip158](Flip158.md) 的 $Q_n(b)$ 定义和 [Bridge158](Bridge158.md) 的 Bell 变换。真实 $M_c$ 与 $Q_n(b)$ 对易。在每行恰为 $c$ 的基矢处，$Q_n(b)$ 对所有向量的作用就是乘 $b$。Perron 单性及此处的非零权重推出 $Q_n(b)h=b h$。这两步由 [anchored](Corner158Perron.lean)、[fixed_row](Corner158Charge.lean)、[charge](Corner158Block.lean) 验证。

Bell 标记为 $2n$ 位，补一个由中心和其余位奇偶性决定的位。$Q_n(b)$ 的值为 $2n+1$ 个符号之和。须保留 $b=+1$ 时有 $n$ 个负号的块，$b=-1$ 时有 $n+1$ 个负号的块。两者均只有 $\binom{2n+1}{n}$ 维。对比全矩阵 $4^n$ 维，节省为约 $\sqrt{\pi n}/2$ 倍，维数仍然指数增长。[sector_size、principal](Corner158Sector.lean) 证明基数及主向量在这个块内非零；[largest](Corner158Largest.lean) 证明块的每个实特征值均满足绝对值不大于真实正主根。自由角核 $C_n$ 还对任意 $b$ 都对易，因此在无补位的 $2n$ 位上保持粒子数。全配分依赖各块，不能只取主块。

## 任意非空宽度的一块恢复

令 $B_n=V^{\otimes n}$，$x,y$ 是两条轴各自的第一个字母。任意 $x,y$ 都有
$$ C_{n+1}[x,y]=B_n (G_{xy}\odot C_n)B_n^\top,\quad
 G_{xy}(u,v)=\sum_a V(x,a)V(y,a)D(a)w_a(u)w_a(v)>0. $$
见 [cut_formula](Corner158Slice.lean)。所以用 $V(1/t)$ 消去两端的核再逐项除 $G_{xy}$ 即可恢复旧角，代入增长公式即得到完整新角。[undo_ok](Corner158Invert.lean) 对任意旧矩阵成立。若只给 $M_c+sM_c^{-1}$，只读首行 $(c,c)$ 和 $(\bar c,\bar c)$ 两块就够，见 [sparse_recover](Corner158Sparse.lean)。这相当于少存一层，不能反复无条件地裁掉许多层，浮点求逆可能病态。

[Words158](Words158.md) 另从对角权的主子式消元着手，含 Jacobi 与有符号场方法。Galois 和具体高阶对数谱的范围见 [Flip158](Flip158.md)。有限域与群论部分并非整体 Lean 证明。

审计 27 个目标、131 个含依赖源码、473 条公理输出，0 警告，无 native_decide。重新运行 python Replay158.py 及 python Audit158.py。下一轮尝试保持守恒块的非负递推与更宽截面。

---

[上一轮](Resume157.md) · [复验说明](docs/2026-12-12.md) · [Lean 清单](Checked158.json) · [验证日志](Verified158.log) · [下一轮](Resume159.md)
