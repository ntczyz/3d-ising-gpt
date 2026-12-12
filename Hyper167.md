# 第 167 轮　消去整格归一化与局部列秩

实参数 $K$ 任意。令 $r=(s,j)$，$s=1$ 为单角代表，$s=0$ 为角 $0,j$ 的异或代表。沿用端口顺序，三条坐标方向的邻角编号依次为 $1,3,7$。对每个方向 $i$，定义

$$
h_i(r)=
\begin{cases}
2 & s=1,\\
4 & s=0,\ j\in\{0,i\},\\
0 & \text{其余}.
\end{cases}
\qquad
C(K,b,h)=
\begin{cases}
\cosh(hK)& b=0,\\
\sinh(hK)& b=1.
\end{cases}
$$

写 $d_i$ 为面标志的三位，$W_K(d,r)=\prod_i C(K,d_i,h_i(r))$。在某方向的四条边中，若正负号数为 $u,v$，则 $\cosh^4 K\,(1+\tanh K)^u(1-\tanh K)^v=e^{(u-v)K}$。三种情况的 $(u,v)$ 分别是 $(3,1),(4,0),(2,2)$。取 $K,-K$ 的半和或半差就得到 $C$。因此

$$
\cosh^{12}(K)\,\mathrm{triple}(\tanh K,s,d,j)=W_K(d,r).
$$

[Hyper167.lean](Hyper167.lean) 的 normalized、from_amplitude、raw_of_ok 对应这条公式及其对真实局部振幅的应用。将 $16\cosh^{12}K$ 乘入每块振幅，偶端口给出 $W_K(d,r)$，奇端口为零。$g$ 块、$N=4g$ 点时 $(16\cosh^{12}K)^g=2^N\cosh^{3N}K$。[Hyper167Grid.lean](Hyper167Grid.lean) 的 original 从原始 $Z$ 直接给出仅含新振幅、相位与核重数的求和，保留任意合法选轴。

## 局部列秩

1. [Hyper167Rank.lean](Hyper167Rank.lean) 的 six 和 independent 给出不带端口字符的 $8\times16$ 热权矩阵的完整列分类与独立性。六列代表依次为单角、空代表、三个邻角配对、其余配对。$K\ne0$ 时取行 $d=2,5$，仅前两列非零。其子式为 $\sinh^2(2K)\sinh^2(4K)\sinh(2K)$。消去这两列后取行 $1,3,7$，分别读出三个邻角配对系数，最后用行 $0$ 读出剩余系数。故秩为 6。$K=0$ 时只有 $d=0$ 行为全 1，其余为零，秩为 1。
2. [Hyper167Gram.lean](Hyper167Gram.lean) 固定 $d$，让 $a$ 遍历 16 个局部仿射平移，$x=\mathrm{code}((0,d),a)$，$U_{a,r}=W_K(d,r)\chi(R(r),x)$。gram、extracted、signed_independent 证明
   $$
   \sum_a U_{a,r}U_{a,t}=16\,\mathbf1_{r=t}\,W_K(d,r)^2 .
   $$
   取 $d=0$ 时所有列的平方和严格为正，故即使 $K=0$，含端口字符的局部矩阵也有 16 个独立列。共享端口拼接后平移受到约束，此局部秩结论不提供全格求和的复杂度下界。

四个模块在 Lean 4.8.0 下分别通过，报告仅列出 propext、Classical.choice、Quot.sound。
