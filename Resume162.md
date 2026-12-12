# 第 162 轮　把局部可行和真正有贡献分开

目标仍是三维 Ising 解析解。接续第 161 轮的 [圈递推](Resume161.md)。

[Fold162Expand](Fold162Expand.lean) 将配分函数按自旋单项式展开。令 $p_e=(u_e,v_e)$ 为单点或双点槽，系数均非负。若任何一对为 $(0,0)$ 则总权为零。其余情形，$U$ 为常数系数 $u_e=0$ 的强制槽，$W$ 为两个系数都非零的槽。令 $F(W)$ 表示把 $W$ 中每个单项式都取为 $+1$ 的自旋配置集。由 [Fold162Dual](Fold162Dual.lean) 的 check_all 和 criterion，
$$
 Z(p)>0 \ \Longleftrightarrow\ \exists T\subseteq W,\ U\triangle T\text{ 为偶集}
 \ \Longleftrightarrow\ \forall x\in F(W),\ \prod_{e\in U}\chi_e(x)=1.
$$
最后一项可在计算中用连通分量实现。把点场接到固定为正的参考点，合并 $W$ 的端点，检查每个自由分量接入的强制端点数是否为偶数。该实现见 [测试说明](TestPos162.md)。Lean 用全体满足约束的符号配置表述，没有形式化并查集程序。

[Fold162Preserve](Fold162Preserve.lean) 验证物理初态 $K\ge0$ 及逐层合并、更新后的系数非负。[Fold162Iter](Fold162Iter.lean) 的 survives、full、real_boxes 证明去掉零贡献子结点后每一步仍精确。[Fold162Gauge](Fold162Gauge.lean) 验证棋盘格变换与任意实数 $K$ 的全盒子公式，先用 $|K|$ 初始化，无场自由边界下 $Z_B(K)=Z_B(|K|)$。

55 次整数复核中均匀样本没有额外零项，一个非均匀四点例的两个局部通过分支分别给 108 和 0。每层正贡献子结点数在样本中与父分支无关。下一轮追查其一般证明，区分相同的支撑与相同的权重。没有得到固定规模的三维解析解。

Lean 4.8.0。python Replay162.py、python Audit162.py。5 个本轮目标、含依赖 69 个源文件、269 份公理输出，零警告，无 native_decide。

---

[上一轮](Resume161.md) · [复验说明](docs/2026-12-12.md) · [Lean 清单](Checked162.json) · [验证日志](Verified162.log) · [下一轮](Resume163.md)
