# 第 154 轮　从单柱二阶递推到八分之一阶的正反馈主根方程

本轮在任意有限横图上保留全部零场均匀 Ising 键。$q=e^K$，$t=\tanh K$，$0<t<1$，$r=(1+t)/2$，$s=(1-t)/2$。对有 $N$ 个顶点的横图 $E$，纵传递 $V_t=\bigotimes\begin{pmatrix}r&s\\s&r\end{pmatrix}$。下文先用

$$
 M=V_t\operatorname{diag}\prod_{\{i,j\}\in E}(1+t\sigma_i\sigma_j).
$$

其正主根记为 $z$。[IsingPair150](IsingPair150.lean) 的物理对称传递 $T$ 仍采用归一化的 $V_t$，横向权为 $\exp(K\sum_E\sigma_i\sigma_j)$，故其主根为 $\alpha=((q+q^{-1})/2)^{|E|}z$。若纵向也用未经归一化的权，还要乘 $(2\cosh K)^N$。最终 [feedback_value](Single154Feedback.lean) 已在 Lean 验证 $\alpha$ 的双向等价式。

## 一根柱与一半通道

切出首位自旋，把其他所有位作为核心，固定首位为正或负时的两块记为 $A,B$。具体是 $V_{\rm core}$ 右乘固定该位后的横向全权对角阵。于是

$$
 M=\begin{pmatrix}rA&sB\\sA&rB\end{pmatrix}.
$$

单柱接在核心点 $i$ 上时 $A=X\operatorname{diag}(1+t\sigma_i)$，$B=X\operatorname{diag}(1-t\sigma_i)$，$X$ 为原核心的 $M$。这在 [Graph](Single154Graph.lean) 的 single_second、single_root 中直接调用 Channel154.attach、forward_transfer 和 transfer。若新增整行 $W$ 位，只挑第一位拆分，其他 $W-1$ 位仍属核心，内边和穿界边全保留。[Dual](Single154Dual.lean) 的 channel_second 不限制首位邻点数。故保留第一位为正的 $2^{W-1}$ 条原配置通道，每条仍有一个旧核心向量。

对任意初始列的纵向轨迹，正、负两块为 $u_n,v_n$。由 $r^2-s^2=t$，
$$
 s v_{n+1}=r u_{n+1}-t A u_n,\qquad
 u_{n+2}=r(A+B)u_{n+1}-t BA u_n .
$$
第二式用了 $sBv_{n+1}=B(sv_{n+1})$，保留次序 $BA$。[Pair](Single154Pair.lean) 的 second 不假设交换性。[Root](Single154Root.lean) 的 root_pencil 证明正主根的等价条件为 $z>0$ 且存在 $u>0$ 满足
$$
 [z^2I-rz(A+B)+t BA]u=0,\qquad t Au<rz u .
$$
最后一个逐点不等式保证恢复出的 $v=(rz u-t Au)/(sz)$ 为正。

令 $F$ 把余下每个自旋取反。$B=FAF$，$F^2=I$。准确的非交换因式分解为
$$
 z^2I-rz(A+B)+t BA
 =[zI-B(rI-sF)][zI-(rI+sF)A].
$$
用全局翻转将正主态对称化，得到一阶正主根方程 $zu=(rI+sF)Au$，全图正向量为 $(u,Fu)$。[Even](Single154Even.lean) 验证乘积与正特征向量的双向转换，[Perron](Single154Perron.lean) 把它接到真实 $T$ 的 PositivePair。

## 两位相对符号与第三位代表

在上述全局翻转商中，首位已固定为正。以 $d=\sigma_1\sigma_2=\pm1$ 为组别，$x$ 为余下 $N-2$ 位，$F$ 仅反转这 $N-2$ 位。定义

$$
 P_d(x,y)=V_{\rm rest}(x,y)\prod_{\{i,j\}\in E}(1+t\sigma_i\sigma_j)
   \quad \text{其中 }\sigma=(+,d,y).
$$

同组与跨组块分别是
$$
 L_d=(r^2I+s^2F)P_d,\qquad B_d=rs(I+F)P_d,\qquad
 \widehat M=\begin{pmatrix}L_+&B_-\\ B_+&L_-\end{pmatrix}.
$$

关键是跨组时前两位竖键无论直接连还是先全翻转，权重都恰为 $rs$。因此 $F B_d=B_d$。这一步用到两条竖键同温。横图不必具有几何对称性，前两位也可以不相邻。$P_d$ 可逆，故 $N\ge3$ 时跨组秩正好是 $2^{N-3}$。Lean 主证明只用偶性，无需此秩等号。

给定 $z>0$，只接受满足 $L_d u<zu$ 对某个 $u>0$ 成立的两个正块。此时 $R_d(z)=(zI-L_d)^{-1}$ 存在，将正向量映到正向量。可用 $(zI-L_d)w=\mathbf1$ 有正解来检验。[Solve](Single154Solve.lean) 从最大分量比证明单射与正性，有限维性给出满射。

由正主向量 $(u,v)$，有 $(zI-L_+)u=B_-v$ 和 $(zI-L_-)v=B_+u$。定义 $x=B_-v$，$y=B_+u$，都在 $F$ 偶空间。于是
$$
 y=B_+R_+(z)x,\qquad x=B_-R_-(z)y .
$$
取第三位为正的代表，$D$ 限制到代表，$J$ 经全反转延拓到偶向量。令 $K_d(z)=D B_d R_d(z)J$。则原始主根条件等价于 $z$ 满足上文的正性检验，且
$$
 \boxed{\exists w>0,\qquad K_-(z)K_+(z)w=w .}
$$
由 $w$ 先恢复 $x=Jw$，再依次恢复 $u=R_+x$，$y=B_+u$，$v=R_- y$，最后经首位全翻转延拓回原图。[Pulse](Single154Pulse.lean) 与 [Eighth](Single154Eighth.lean) 给出双向证明。

## 把内部求解也切到八分之一

每个 $L_d$ 的阶数仍为 $2^{N-2}$。沿第三位写成 $\begin{pmatrix}A&B\\C&D\end{pmatrix}$。用 $Y=(zI-A)^{-1}B$，$S=D+CY$。对于输入 $(x_0,x_1)$，先解
$$
 a=(zI-A)^{-1}x_0,\quad
 v=(zI-S)^{-1}(x_1+Ca),\quad u=a+Yv.
$$
原块安全当且仅当 $A,S$ 都通过上述正性检验。[Schur](Single154Schur.lean)、[Cut](Single154Cut.lean) 验证等价性和解的恢复。[Feedback](Single154Feedback.lean) 的 feedback_value 对任意 $N\ge3$ 的图，将两组小系统与一条反馈方程的条件合并成与 $\alpha$ 等价的判据。全部线性求解和最后的特征方程均在 $2^{N-3}$ 阶进行。程序核验时另外生成全矩阵作独立检查。

该降维使用依赖 $z$ 的有理响应。任意初态的二阶递推仍保留一半配置通道。主根方程规模仍以 $N$ 指数增长，迭代同一操作时 $S$ 通常已失去原始逐键乘积结构。尚未证明跨宽度的固定维数闭合。

## 整数复核

[Single154Check.py](Single154Check.py) 从八分之一阶的反馈和两次小线性求解产生浮点试向量。将其恢复到全图后取整为严格正向量 $w$，用原始配置矩阵的整数分子直接核验所有分量
$$
 \min_i(Mw)_i/w_i\le z\le\max_i(Mw)_i/w_i .
$$
区间端点是有理数，另验两对角块在区间下端均已有严格正上界向量。试根并不决定证书的有效性。全部 [24 组结果](Single154Check.json) 的 $z$ 区间宽度小于 $8\times10^{-15}$，相同图与温度的相邻、最远两组选点证书均重叠。每组另取有正负分量的初始列作整数检验，正确次序 $BA$ 都通过，故意换成 $AB$ 都失败。下表列 $q=2349/1882$ 的近似值。

| 自由横图 | 原阶数 | 反馈和单次求解阶数 | $z$ | $\alpha$ |
|---|---:|---:|---:|---:|
| $2\times2$ | 16 | 2 | 1.013816993 | 1.117606969 |
| $2\times3$ | 64 | 8 | 1.026236575 | 1.217094149 |
| $2\times4$ | 256 | 32 | 1.038911933 | 1.325569711 |
| $3\times3$ | 512 | 64 | 1.049981336 | 1.406598610 |
| $2\times5$ | 1024 | 128 | 1.051758654 | 1.443733661 |

Lean 4.8.0 从 Single154Pair 起，依次为 Root、Even、Graph、Perron、Dual、Solve、Pulse、Eighth、Schur、Cut、Feedback。每份源码均有同名日志，核心定理只用标准公理。Python 需 NumPy，整数证书与轨迹检查独立于 Lean。[SHA256 校验表](Single154Checks.json) 收录源码、日志、脚本、结果及本文。
