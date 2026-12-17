# 第 227 轮　从真实格边到三维周期格的低频方差

本轮补齐[第 226 轮第 3 节](../proof226/Mass.md)在 Lean 里的缺口。温度耦合 $K$ 保留为实变量。主定理 [`Six227.torusCap`](Endpoint227.lean) 对任意正整数 $n$ 的三维周期格 $(\mathbb Z/(2n)\mathbb Z)^3$ 成立。

每个格点标出三个正方向的键。均匀外场 $h$ 下的有限体权重和每点磁化为

$$
 w(\sigma)=\exp\!\left(K\sum_x\sum_{a=1}^{3}\sigma_x\sigma_{x+e_a}
                  +h\sum_x\sigma_x\right),\qquad
 m=\frac1{|V|}\left\langle\sum_x\sigma_x\right\rangle_{K,h}.
$$

当 $K>0,\ h>0$，取任意实函数 $u$ 满足 $L_Ku=Kq\,u$，$0\le q\le4$。这里 $L_K$ 沿每个轴向的两条邻键各计权 $K$。记 $S_u=\sum_i u_i\sigma_i$。得到

$$
 \boxed{\quad q\,\operatorname{Var}_{K,h}(S_u)\ \le\ 5\sum_i u_i^2.\quad}
$$

在 $q=0$ 时该式只给平凡比较。更强的 [`actualIR`](Endpoint227.lean) 对任意非负本征值 $\omega$ 都给
$(h/m+\omega)\operatorname{Var}(S_u)\le\sum_i u_i^2$。
两式使用上面有限和所定义的 $m$。主定理不需要调用者提供磁化的数值、正性或先验估计。

## 删去一条真实的键

[`Bond227`](Bond227.lean) 复用[第 198 轮的热权重](../proof198/Thermal198.lean)。记 $t=\tanh K$，$\tau=\tanh h$，$E'=E\setminus\{e\}$，$e$ 的端点为 $i,j$。恢复这条键给出因子 $1+t\sigma_i\sigma_j$，常数 $\cosh K$ 在均值中消去。分子增加 $t$ 倍的另一端磁化分子，分母不减。结合铁磁单调性，

$$
 m_i(E')\le m_i(E)\le m_i(E')+t\,m_j(E').
$$

[`Isolated227`](Isolated227.lean) 在孤立点先移去其外场，翻转该点使奇矩逐项相消，再放回外场得到 $m_i=\tau$。其他分量可以仍有任意多条键。

[`subDegree`](Degree227.lean) 对边标签集合直接强归纳。对所有最大度不超过六的有限图，若 $K,h\ge0$ 且 $t<1/5$，则

$$
 \tau\le m_i(E),\qquad
 (1-5t)m_i(E)\le\big(1-5t+\deg_E(i)t\big)\tau .
$$

归纳中 $j$ 在 $E'$ 中至多五度，所以 $(1-5t)m_j(E')\le\tau$。代回正好补足 $i$ 少掉的一个度数。平行边的标签互异，自环按两个端点计度，证明都适用。没有用去掉这条边之前的六度估计去替代五度估计。

## 真实温度和周期边界

1. [`Temp227`](Temp227.lean) 证明 $\tanh x\le x$（$x\ge0$），并将归纳结论转回指数权重。在 $h>0$ 下有 $m_i>0$。当 $K<1/5$ 时使用 $t\le K$ 及[有效质量比较](../proof226/Heat226.lean)，当 $K\ge1/5$ 时用正性。两侧合得 $4(1/5-K)m_i\le h$。
2. [`Axis227`](Axis227.lean) 把每条键标记为方向与出发点。三个位移置换各贡献一次入度和一次出度。遍历自旋后，两种方向上的矩阵元各带 $K/2$，合起来还原原先每条键的 $K$。
3. [`Total227`](Total227.lean) 在同一配分函数下把单点均值加总，给出 $0<m$ 及 $4(1/5-K)\le h/m$。
4. [`Cubic227`](Cubic227.lean) 验证三个位移的矩阵逐项等于 [`Infra226.torus`](../proof226/Torus226.lean)。在边长为二时，向前与向后走到同一邻点，两个标签都保留。在此约定下与第 226 轮的拉普拉斯完全相同。
5. [`Endpoint227`](Endpoint227.lean) 调用 `Infra226.torusIR`。由 $0\le q\le4$ 得 $q/5\le Kq+h/m$，与带质量的方差上界合成主定理。

## 验证范围

[源码清单](Checked227.json) · [逐条公理记录](Verified227.log) · [第 226 轮的无限体推导](../proof226/Capacity.md) · [有限小格反例](../proof226/Check226.log)

本轮补的是有限格形式证明。实本征方向的条件直接写在 Lean 定理中。将其改写成三角波、取无限体与正相极限、对差谱积分及三维换元仍有书面步骤。不能将无限体撤场式直接代到双周期小格，那里已有约 91.3 倍的反例。方差控制本身不产生等耦合三维模型的全温闭式，也不排除这类闭式。
