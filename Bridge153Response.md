# 在目标图上直接计算平均读数

沿用 [Bridge153](Bridge153.md) 的符号。给定任意有限实矩阵 $M$ 与实函数 $f(i,j)$，定义
$M_s(i,j)=M(i,j)(1+s f(i,j))$。设 $P_f(s)=\operatorname{test}_{R,l}(M_s,y)$。

## 单词与拼接词

[Bridge153Slope](Bridge153Slope.lean) 的 **test_slope** 和 **test_span** 证明

$$
 P_f'(0)=
 \sum_{\gamma\in\mathrm{pack}(+,\,\mathrm{words}(R,l),1)}
 y^{|\gamma|}\,w_M(\gamma)
 \sum_{a=1}^{|\gamma|} f(\gamma_{a-1},\gamma_a),\qquad \gamma_0=+.
$$

这里拼接词包括终点。同一公式取 $f=1$ 时，最内层和恰为词长。导数在整个实轴的多项式上计算，无需 $f$ 有界或 $M$ 正定。更一般地，拼接 $k$ 个词的带标记权和为 $(P_f^k)'(0)$。当 $P_f(0)=1$ 时，此量等于 $kP_f'(0)$。因此所有 $k\ge 1$ 在长度加权后给出同一个平均值。Lean 接口 **average_slope** 使用 $k=m+1$ 的编号。

## 保留温度参数的目标空间公式

$m$ 个辅助孤立点竖直耦合为 $t=\tanh K$，目标矩阵 $X=T_{J,G}(t,q)$，$q=e^K$。固定联合根 $y$，测量函数只依赖目标配置。计算

$$
 D_f(s)=
 [\mathcal P_{R,w}(F_m(y X_s))]_{++},
 \qquad
 \langle f\rangle=\frac{D_f'(0)}{D_1'(0)} .
$$

扰动时始终固定 $y$。这里 $D_1$ 指每条边的读数恒为一。其导数为联合单词的期望真实长度，物理正根下严格大于零。[Bridge153Response](Bridge153Response.lean) 的 **tilted_triangle** 由任意因子核的精确消元给出 $D_f=P_{\mathrm{readRight}(f)}$。**physical_ratio** 对任意满序孤立点证明平均值的导数商，**pair_response** 对 [Solve153](Solve153.lean) 中的 Pair 同时证明分母严格正以及所有拼接词数的等式。

实现中可用双数 $A+\epsilon B,\epsilon^2=0$，或成对块矩阵 $\left(\begin{smallmatrix}A&B\\0&A\end{smallmatrix}\right)$。初值 $A=yX,\ B=y(X\odot f)$，后缀中每个门对两块使用同一物理位。所有更新只用矩阵加减乘和常数缩放，右上元即所求导数。Lean 直接证明真实导数，块矩阵实现有独立的精确算术核对。

[Bridge153SlopeCheck.py](Bridge153SlopeCheck.py) 在固定有理数 $q=16/9,t=175/337,y=3/5$ 下比较三角表双数和原始联合图直接消元的多项式插值，后者用次数上界 $R^{|I|+|J|}$。8 组小图、24 次导数对比全部吻合，其中 15 次又独立生成完整路径并逐项加权。读数含非对称函数、常值一和反对称函数。[记录](Bridge153SlopeCheck.json) 报告逐组无约分误差的有理数结果。测试点 $y$ 不要求为根，检验的是单词导数恒等式。多词平均值相等的 Lean 定理另外要求根等式。

