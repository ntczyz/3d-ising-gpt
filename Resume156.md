# 第156轮　带中心行的精确角传递

接续[第 155 轮](Resume155.md)。三维零场最近邻均匀 Ising 模型，目标保持为解析解。本轮把反向传递接入实际格点配分和任意有限点自旋乘积。推导依赖有限和，不用临界指数或无限体自由能。

## 正向表示与反向传递

给定每一列横图 $(I,F)$，整块为 $I\times[-n,n]^2$，边界自由。令 $W=|I|, t=\tanh K$，$D$ 和 $V$ 同 [Principal155](Principal155.md)。中心行取 $c$。一条轴的权重为 $w_c(u)=\prod_{j=1}^n D(u_j)V(u_{j-1},u_j)$，$u_0=c$。用无末态角矩阵 $C_n$ 及 $M_c=\mathrm{diag}(w_c) C_n$，定义 $A_c=D(c)M_c^4$。真实配分精确等于

$$ Z=(\cosh K)^{|F|(2n+1)^2}(2\cosh K)^{4W n(2n+1)}
 \sum_c \mathrm{tr}(A_c). $$

[partition](Bridge156Read.lean) 对任意实 $K$ 成立。[Bridge156](Bridge156.md) 给出对多点量与原始网格的检验。正温度、铁磁 $K>0$ 下，若横图二分，取染色 $b$，令 $c'=b\oplus c$，$g$ 为从反色开始的逐行交错翻转，$S$ 是轴上自旋乘积的符号矩阵，$\mathcal J(B)=S(B^g)^\top S$。记
$$d=(1-t^2)^{|F|},\qquad v=((1-t^2)/4)^W,\qquad
 s=\rho_n(dv)^n,\qquad q=d s^4,$$
其中 $\rho_n$ 见第155轮。则
$$ M_c\mathcal J(M_{c'})=sI,\quad
 (\det M_c)^2=s^{2^{Wn}},\quad A_c\mathcal J(A_{c'})=qI.$$
见 [cross](Corner156Cross.lean)、[det_square](Corner156Det.lean)、[mass_cross](Corner156Dual.lean)。中心行反转是恒等式本身的一部分。

在 $b_i=1$ 的一位选 $c_i=0$ 作代表，用 $R=A_c+qA_c^{-1}$，$P_0=2I,P_1=R,P_{k+2}=RP_{k+1}-qP_k$。[pair_traces](Corner156Fold.lean) 和 [all_centers](Corner156Sum.lean) 验证 $\mathrm{tr}(P_k)=\mathrm{tr}(A_c^k)+\mathrm{tr}(A_{c'}^k)$。$k=1$ 的 [folded_partition](Corner156Sum.lean) 直接还原原始 Boltzmann 配分。这是同一截面的幂次递推，尚未给出跨尺寸的标量闭式。显式逆在浮点下可能不稳定，实际计算可用交错反转。

## 独立模式障碍

若中心行有 $m$ 条互不共点的异号横边，令 $a=(1-t^3)/(1+t^3)$。对 $n,k\ge1$，有 $\mathrm{tr}(M_c^k)\le a^{mk}\mathrm{tr}(M_+^k)$，相应正主根 $\lambda_c\le a^m\lambda_+$。见 [Flip156](Flip156.md)、[Words156](Words156.md)。结合交叉配对和行列式，当 $F$ 非空且二分时，固定全正中心的 $M_+$ 及对称半权形式都没有完整独立非负二值乘积谱。见 [no_independent](Flip156Obstruction.lean)、[no_half_independent](Flip156Half.lean)。该证明不排除所有中心合并后的乘积谱，亦不排除其他解析解。

核验为 25 个目标、含依赖 103 个源码、386 条公理输出，零警告，无补证占位，无 native_decide。python Audit156.py 审计，python Replay156.py 重编。下一轮试一张加和核恢复无末态角矩阵，验证跨尺寸递推及合并中心后的二值模式障碍。

---

[上一轮](Resume155.md) · [复验说明](docs/2026-12-12.md) · [Lean 清单](Checked156.json) · [验证日志](Verified156.log) · [下一轮](Resume157.md)
