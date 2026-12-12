# 第 155 轮　棋盘翻转、角矩阵对偶与条带拆分

## 四个局部恒等式

[Flip155.lean](Flip155.lean) 直接调用 Pauli149.plane、Tile148.V、Tile148.flip 和 Tile148.parity。记 $D(x)=\prod_{ij\in F}(1+t\sigma_i\sigma_j)$，$V(x,y)=\prod_i\frac{1+t\sigma_i(x)\sigma_i(y)}{2}$，$\chi(x)=\prod_i\sigma_i(x)$。翻转掩码 $b$ 在值为真时反转该点，$\bar b$ 为逐位取反，翻转后的配置写成 $x^b$。四个恒等式对任意实数 $t$ 成立，物理情形取 $t=\tanh K$。

* plane_pair 要求掩码在每条横边的两端相异。这使每条横边的自旋积反号，因而 $D(x)D(x^b)=(1-t^2)^{|F|}$。
* vertical_pair 在每个纵向点恰好翻转一端，故 $V(x,y)V(x^b,y^{\bar b})=((1-t^2)/4)^{|I|}$。
* vertical_same 在对应点同时翻转两端或都不翻，故 $V(x,y)=V(x^b,y^b)$。
* vertical_parity 给出 $\sum_y V(x,y)\chi(y)V(y,z)=t^{|I|}\chi(x)\mathbf1_{x=z}$。逐点两项求和，得到 $t\,\sigma_i(x)\mathbf1_{x_i=z_i}$，再按有限函数空间的乘积公式合并。

四式中只有第一式需要横图二分及所给掩码与二分相容。最后一式直接计算，无需假设 $t\ne0$。[Lean 4.8 日志](Flip155.log) 所列定理均只依赖标准公理。[校验表](Flip155Checks.json) 覆盖源码、日志和本文。

## 任意尺寸的角矩阵对偶

令 $W=|I|$，$d=(1-t^2)^{|F|}$，$v=((1-t^2)/4)^W$。对由 $n$ 行配置构成的边界 $u$，定义

$$
s_n(u)=\prod_i\chi(u_i),\qquad S_n=\operatorname{diag}(s_n),\qquad
g_b(u)=(u_0^b,u_1^{\bar b},u_2^b,\ldots).
$$

写 $A^{g_b}(u,w)=A(g_b(u),g_b(w))$。因为 $g_b$ 自逆，换元后 $(AB)^{g_b}=A^{g_b}B^{g_b}$。对 [Corner155.square](Corner155.lean) 的角矩阵 $C_n$，已在 [Flip155Dual.duality](Flip155Dual.lean) 证明

$$
C_n S_n C_n^{g_b}=\rho_n S_n,\qquad
\rho_n=t^{W n(n+1)}(1-t^2)^{|F|n^2}
\left(\frac{1-t^2}{4}\right)^{Wn(n-1)}.
$$

这里按 $a^0=1$ 约定，$n=0$ 时第三个指数取零。证明不除以 $t$、$1-t^2$ 或任一矩阵，所以等式还覆盖 $t=0,\pm1$。有限二分横图和任意自然数 $n$ 均允许。

1. [Flip155Wire](Flip155Wire.lean) 验证 $K_n(u,w)=\prod_i V(u_i,w_i)$ 对称且 $K_n^{g_b}=K_n$。将带符号的内部求和拆到每行，用 vertical_parity 得 $K_n S_n K_n=t^{Wn} S_n$。同时，起点为 $a$、长度为 $n$ 的分支权重与其从 $a^b$ 出发且其余点交替翻转的副本相乘，恰等于 $(dv)^n$。
2. [Flip155Core](Flip155Core.lean) 处理增加一层后的内部矩阵 $H=\operatorname{core}(C_n)$。首行必须相等，所以其配对提供 $d$。求和变量所在的分支配对提供 $(dv)^n$。由 $C_n$ 在相反起始掩码 $\bar b$ 下的归纳假设，余下两条外边界必须相同，故外侧分支也能配对，另得 $(dv)^n$。合起来有 $H S_{n+1} H^{g_b}=d(dv)^{2n}\rho_n S_{n+1}$。
3. 调用 grow_square，$C_{n+1}=K_{n+1} H K_{n+1}$。仅用矩阵乘法结合律即可先消去中间一对 $K_{n+1}$，再消去一对内部矩阵，最后消去外侧一对 $K_{n+1}$。因此 $\rho_0=1$，$\rho_{n+1}=t^{2W(n+1)}d(dv)^{2n}\rho_n$，与上面的闭式一致。[核验日志](Flip155Dual.log) 包括闭式递推和矩阵等式。

这项消元需要第二份边界按掩码交替翻转，并在中间插入奇偶符号。通常配分函数中的无符号求和还未由此消去。此处没有得到无限三维模型的解析解。

## 奇偶条带拆分

[Flip155Strip](Flip155Strip.lean) 给出在条带两端各添一行后的乘积与求和公式。[Flip155Zip](Flip155Zip.lean) 的 zip 把 $x,c,y$ 拼成 $x,c,\operatorname{rev}(y)$，用于奇长度。[Flip155Duo](Flip155Duo.lean) 的 duo 把 $x,y$ 拼成 $x,\operatorname{rev}(y)$，用于偶长度。两侧变量都从外向内编号。给物理顺序下的条带添加左右端点 $b,e$ 恰对应在 $x,y$ 的开头分别添上 $b,e$。

对任意对称 $V$，在 [Bridge155.glow](Bridge155Glow.lean) 中应用这两个拆分，有以下精确的中间权重。

* 奇长 $2n+1$ 时，若外侧中央行为 $k$，内部中央行为 $c$，两侧使用从 $b,e$ 到 $c$ 的 strip，中间尚余 $D(c)V(k,c)$，须对 $c$ 求和。
* 偶长 $2n$ 时，两侧使用不含末端跨接边的 strand，中间尚余 $V(\operatorname{lastOf}(b,x),\operatorname{lastOf}(e,y))$。在 $n=0$ 时这正是 $V(b,e)$。

两条恒等式对任意残留权重 $h$ 成立。分别见 [glow_zip 日志](Flip155Zip.log) 与 [glow_duo 日志](Flip155Duo.log)。

