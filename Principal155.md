# 第 155 轮　真实主向量的历史基和半行下界

考虑零外场的均匀最近邻长方截面。每行横图为 $(I,F)$，$W=|I|$，每个字母 $x$ 是一行自旋。写 $t=\tanh K,\ K>0$。取
$$D(x)=\prod_{ij\in F}(1+t x_i x_j),\qquad
 V(x,y)=\prod_i(1+t x_i y_i)/2.$$
横向复制 $H+2$ 行，按行方向用 $V$ 连接，相邻时层也按同行用 $V$ 连接。层矩阵 $T$ 的点权和层内边都收在到达时刻。$Th=\alpha h$，$\alpha>0,h>0$。整体公共标量不影响 $h$。$h_b$ 表示固定第一行字母为 $b$ 后的列向量。沿用第154轮的 $A_b$，将余下 $H+1$ 行作核心，$M_{ij}=V(i,j) A_j$。因 $A_j$ 把行间键写成未除 2 的因子，重排坐标后 $M=2^{W(H+1)}T$。[main_eigen](Corner155Strong.lean) 验证该倍数。

## 结论及含义

[principal_basis](Corner155Principal.lean) 证明对 $L=H+1$，
$$ \left\{A_{w_1}\cdots A_{w_L}h_{w_L}: w\in X^L\right\} $$
线性无关。列数与核心配置数相同。末字母在最后一个 $A$ 处和 $h$ 中各出现一次。把末态换成与历史无关的全 1，是 [154 轮自由态](History154.md)。这里末态是扩大后真实正主向量。

[static_lower](Corner155Static.lean) 给出无需显式出现主根的版本。取一个非零非负组合 $h[a]=\sum_i a_i h_i$ 和 $m$ 个允许任意实符号的固定观测 $h[P_s]$。如果
$$h[a]=\sum_{s=1}^{m}\sum_{d=1}^{H}
\sum_{w\in X^d} c_s(w) A_{w_1}\cdots A_{w_d}h[P_s],$$
则 $2m\ge 2^W$。系数没有大小、正性或可计算性限制，可依赖 $K,h,\alpha$。低阶情形将未用的系数置零。证明把长度 $d$ 的系数乘 $\beta^d$，其中 $\beta=2^{W(H+1)}\alpha$，再用 $M^kh=\beta^kh$ 提到相同总深度。于是 [混合观测消元](Corner155Mixed.lean) 的非零历史系数与主态历史基矛盾。若所有观测都必须可推进且至少一个非零，[all_targets](Corner155Mixed.lean) 还排除完全有符号的小型自闭系统。

**限制**　禁止零次项，否则复制目标本身即可。没有排除非线性函数、独立加入其他矩阵、长于 $H$ 的字、只求标量主根或另外一种解析表示。即使独立，历史基也可能极病态。参考 [数值长精度复核](Bridge155Precise.json)。该下界是代数精确性结论，不是近似秩下界。

## 证明入口

1. [last_grid](Corner155History.lean) 在每列除以明确正因子 $2^{W L^2}\prod_iD(w_i)$，得到带末态的方格求和。详见 [格点图与切法](Bridge155Principal.md)。
2. [weighted_matrix](Bridge155Combine.lean) 将方格按对角线拆成 $T_1\,\mathrm{diag}(\prod_i D(d_i))\,T_h^\top$。自由三角 $T_1$ 的满秩由自由方格满秩推出。
3. [反射正定](Words155Reflection.lean) 证明真实 $h$ 在中间切开后严格正定。偶数行在键上切开，奇数行对每个中心字母分别成立。证明在有限矩阵内完成，含严格性和半正锥极限。参见 [Words155](Words155.md)。
4. [peel_even、peel_odd](Corner155Shell.lean) 在每次去掉首尾时把旧外部指标和新外部指标一起保留。奇数宽用正权合同之和，偶数宽还用 $V(\sqrt t)V(\sqrt t)^\top=V(t)$ 的逐项乘法。[tri_full](Bridge155Full.lean) 归纳合成，[end_full](Corner155End.lean) 得到 $T_h$ 满秩。只对固定外部指标分别正定无法代替整体正定。
5. [principal_lower](Corner155Principal.lean) 针对原始配置观测。[Corner155Net](Corner155Net.lean) 至 [Corner155Static](Corner155Static.lean) 完成一般实系数组合，均以真实主态为输入。

## 另一个可用于求解的恒等式

无末态的方形角矩阵 $C_n$ 满足 [grow_square](Corner155.lean)。若横图二分，令 $S$ 是边界自旋积的对角符号矩阵，$g$ 从一行染色开始交错反转，$C^g(u,v)=C(g u,g v)$。则
$$ C_n S C_n^g=\rho_n S,\qquad
 \rho_n=t^{W n(n+1)}(1-t^2)^{|F|n^2}
 ((1-t^2)/4)^{W n(n-1)}.$$
[duality](Flip155Dual.lean) 无需改变 $K$，参见 [推导](Flip155.md)。向真实格点还需补中心行及四根轴的权重。第156轮接此问题。

复核方法为运行 python Audit155.py。重新编译用 python Replay155.py，并再次运行审计。Lean 4.8.0 的 47 个当轮目标，119 个含依赖源码，433 条公理输出，0 警告，无补证占位，无 native_decide。
