# 第 156 轮　角矩阵的独立模式检验

令 $t=\tanh K$，$0<t<1$。横图 $F$ 非空、二分，行配置的全正值记为 $+$。边界长 $n\ge1$。令 $C_n$ 为第 155 轮角矩阵，$P_c=\operatorname{diag}(\operatorname{wire}(D,V,c,\cdot))$。固定中心行 $c$ 时，外边界上的两份半权合成

$$
H_c=P_c^{1/2} C_n P_c^{1/2},\qquad
M_c=P_c C_n,\qquad M_c P_c^{1/2}=P_c^{1/2}H_c.
$$

四角粘合的权重为 $D(c)\operatorname{tr}(H_c^4)$。中心行自身的权重在四个角之外算一次。[Flip156Half](Flip156Half.lean) 证明相似关系、任意幂的迹相等，并把下文的排除结论转给对称半权矩阵。

## 任意次幂的迹比较

若 $F$ 有 $m$ 条互不共端点的边跨越 $c$ 的符号变化，则任意整数 $k\ge1$ 满足

$$
0<\operatorname{tr}(M_c^k)\le
\left(\frac{1-t^3}{1+t^3}\right)^{mk}\operatorname{tr}(M_+^k).
$$

特别地，$m=1$ 已足以严格区分棋盘中心与全正中心。在 $k=4$ 时，同一上界可乘 $D(c)/D(+)$，直接比较固定中心的四角权重。

令 $x,y$ 为外圈第一行中一条横边的两端。将一条横键与两条中心连接键放在一起。略去双方相同的 $1/4$，三因子乘积为

$$
\begin{aligned}
E_+&=(1+tx)(1+ty)(1+txy)
  =(1+t^3)+(t+t^2)(x+y+xy),\\
E_-&=(1+tx)(1-ty)(1+txy)
  =(1-t^3)+(t-t^2)(x-y+xy).
\end{aligned}
$$

$(1+t^3)E_-$ 的每个 Walsh 系数的绝对值均不超过 $(1-t^3)E_+$ 中的对应系数。常数项相等，另外三项的差均为 $2t^2(1-t^2)$。这里三个因子在单角的迹中形成三角形。在多个角相乘时，仍然逐个沿用每角自己的第一行。

[Flip156](Flip156.lean) 定义 Dom，以带非负主系数的字符之和同时表示两方函数，并要求每对系数都满足上述绝对值支配。乘法与对内部自旋求和都保持这一关系。后一条用字符在翻转群上的总和非负直接证明。[Flip156Grid](Flip156Grid.lean) 把这一事实用于真实 square 中的每一条边和内部求和。[Flip156Triangle](Flip156Triangle.lean) 核验三因子局部式。[Flip156Match](Flip156Match.lean) 抽取任意给定的互不共端点的切边，并把剩余边接回。[Flip156Trace](Flip156Trace.lean) 在任意矩阵幂上迭代。trace_pack 使用无除法形式，故也适用 $0\le t\le1$。[Flip156Strict](Flip156Strict.lean) 另证正性和严格不等式。

## 为什么这排除独立模式

[Corner156Cross](Corner156Cross.lean) 与 [Corner156Det](Corner156Det.lean) 给出 $M_+S B=zS$ 及 $(\det M_+)^2=z^N$。这里 $N$ 是矩阵维数，$S^2=I$，$B$ 是棋盘中心矩阵经边界重排并转置的结果，$z>0$。因此 $\operatorname{tr}B<\operatorname{tr}M_+$。

假设 $M_+$ 有一组完整实特征基，特征值可按置换 $\tau$ 配对，且 $\lambda_i\lambda_{\tau(i)}=r\ge0$ 为常数。行列式给 $r^N=z^N$，故 $r=z$。若 $P$ 是特征向量矩阵，则 $SP$ 是 $B$ 的特征向量矩阵，特征值按 $\tau$ 重排，导致两迹相等，矛盾。任意完整独立模式谱 $\lambda_\epsilon=a\prod_{j:\epsilon_j=1}q_j$、$q_j\ge0$ 都能用逐位补码配对，因而也被排除。

[Flip156Spectrum](Flip156Spectrum.lean) 完成抽象矩阵步骤。[Flip156Obstruction](Flip156Obstruction.lean) 的 no_reciprocal 和 no_independent 将其接入真实 $M_+$。[Flip156Half](Flip156Half.lean) 的 no_half_independent 给出对 $H_+$ 的结论。该证明约束完整实特征基的谱，允许重复特征值和任意编号。没有排除保留交互项的构造、中心扇区合并后的表示、仅针对主特征值的公式或三维模型的其他解析解。

## 精确实例

[Flip156.py](Flip156.py) 和 [输出](Flip156.txt) 独立用符号与整数核验。这一段计算由 SymPy 完成。前面各节的迹不等式与排除定理由 Lean 4.8 验证。

若 $W=1,n=2$，横图没有边。$A=1024 M_+$ 的特征多项式恰为

$$
p(x)=x^4-Tx^3+U x^2-sT x+s^2,\qquad
T=64(1+t^2)(1+7t^4),\quad s=4096t^6(1-t^2)^4,
$$
$$
U=4096 t^2(1-t^2)(2t^{12}+10t^{10}+27t^8+10t^6+10t^4+4t^2+1).
$$

取 $a,b$ 为 $y^2-Ty+U-2s=0$ 的两根，便有 $p(x)=(x^2-ax+s)(x^2-bx+s)$。正谱时按降序写为 $l_1,\ldots,l_4$，则 $l_1l_4=l_2l_3=s$，可取独立模式比 $l_2/l_1,l_3/l_1$。这只是四个正根的特殊情形。

在 $W=2,n=2$、$t=2/9$ 时，棋盘中心与全正中心的迹之比精确等于 $10350051410643686191289/10648433676107441576329$。两个矩阵行列式相同，各自均违反自配对必要关系。$t=2/9$ 仅作整数检验，任意 $0<t<1$ 的排除结论来自上文的证明。

[校验表](Flip156Checks.json) 包括本轮 Flip156 系列源码、日志、说明与计算记录。

