# 第 160 轮　镜像双键的收缩与非对称权

## 按分量求和

沿用 [Tile148.spin](Tile148.lean) 的布尔编码，false 表示 $+1$。顶点集 $I$ 有限，$a_i=\operatorname{spin}(A_i)$，$P\subseteq I$ 在镜面上固定 $a_i=1$。边按标签 $e\in L$ 指定端点 $E(e)=(u_e,v_e)$。以 $S,T$ 表示选中、未选中双键的标签集。点场也按标签 $b\in H$ 和端点 $\phi(b)$ 指定。对应镜像问题时 $T$ 取全部双键中删去 $S$ 后的标签。

设 $q:I\to J$ 表示选中边的连通分量。记 $\bar E(e)=(q(u_e),q(v_e))$，$\bar\phi=q\circ\phi$。则对任意实 $t$，
$$
\begin{aligned}
&\sum_{a:\,a|_P=+1}
 \prod_{e\in S}t(1+a_{u_e}a_{v_e})
 \prod_{e\in T}(1+t^2a_{u_e}a_{v_e})
 \prod_{b\in H}(1+t a_{\phi(b)})\\
&\quad=(2t)^{|S|}\sum_{\sigma:\,\sigma|_{q(P)}=+1}
 \prod_{e\in T}(1+t^2\sigma_{q(u_e)}\sigma_{q(v_e)})
 \prod_{b\in H}(1+t\sigma_{\bar\phi(b)}).
\end{aligned}
$$

[Words160](Words160.lean) 的 Contracts 要求 $q$ 满射，选中边两端同像，且沿选中边取值相同的配置在每个纤维上常值。因此 $a=\sigma\circ q$ 是双射，固定中心的条件只需对 $q(P)$ 逐点施加一次。push 允许任意附加函数，contract 是硬相等限制版，double_contract 增加 $(2t)^{|S|}$。[Words160Components](Words160Components.lean) 的 canonical 用选中边关系的自反、对称、传递闭包取商生成上述映射，canonical_sum 不再需要外给分量。只要选中任意一条非自环边，strictly_smaller 就有 $|J|<|I|$。

[Words160Free](Words160Free.lean) 的 exact_count 证明剩下的合法配置数恰为 $2^{|J|-|q(P)|}$。若收缩造成 $\ell$ 条未选中自环与 $h$ 个落到固定点的点场，clean 可抽出 $(1+t^2)^\ell(1+t)^h$。整个过程中边和点场始终按原标签乘积，所以出现平行边、重复点场时保留全部重数。

## 保持原几何时的非对称化

对下一镜面，记 $x=\sigma_i\sigma_j,\ a=a_i a_j$，均取 $\pm1$。两侧因子允许不同非负参数 $f,g\in[0,1]$。有
$$(1+fx)(1+gxa)=(1+fg\,a)+x(f+g\,a).$$
令 $M=\max(f,g),\ m=\min(f,g)$，$\eta(a)=a$ 若 $f<g$，否则 $\eta(a)=1$。于是
$$f+g\,a=\eta(a)(M+m\,a)=M(1+\rho a)\eta(a),\quad
 \rho=\begin{cases}m/M&M>0,\\0&M=0.\end{cases}$$
$M,\rho,fg$ 仍在 $[0,1]$。$M=0$ 时活跃权为零，不作除法推理。所有 $f<g$ 的选中边共同贡献 $\prod a_{u_e}a_{v_e}$，并入外源即可。同一顶点重复偶数次时自旋相乘为 1。$f=g>0$ 时 $\rho=1$，故硬相等可以保留为 $(1+a_i a_j)/2$，允许先不收缩。

以上由 [Words160Asym](Words160Asym.lean) 的 scalar、active、normalized、all_ranges、zero_active、active_product 和 hard_product 验证。另由 [Words160Power.local_pow](Words160Power.lean)，若 $f=t^u,\ g=t^v$，未选权为 $t^{u+v}$。活跃项提取 $t^{\min(u,v)}$ 后新权为 $t^{\max(u,v)-\min(u,v)}$，仅 $v<u$ 时额外插入 $a$。这个代数恒等式没有除法，对任意实 $t$ 成立。

五件 Lean 4.8 源码的同名日志列出的公理均属于标准三项。本分支证明固定一次边选择后的变换。镜像投影本身见 [Corner160Flow](Corner160Flow.lean)。

