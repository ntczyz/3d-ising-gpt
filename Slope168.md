# 第 168 轮　固定一列后的物理原像与斜率投影

对任意实数 $K$，保持 [第 167 轮局部编号](Hyper167.md)。设 $L$ 是把立方端口接到物理顶点的映射，$R=\mathrm{words}(L)$ 是所有可实现的全格标签。$r\in R$ 固定后，区分两种列和

$$
D_r(K)=\sum_{\ell\in R}\mathrm{value}(K,L,\ell,r),\qquad
Z_r(K)=|C|D_r(K),\qquad C=\ker(\mathrm{record}(L)).
$$

第一式是 [Grid167.column](Gate167Column.lean) 左侧去掉核重数的部分。第二式是原始配分函数中该列的物理贡献。原格满足顶点数等于块数四倍。此时 $Z(K)=\sum_{r\in R} Z_r(K)$。

## 1　局部符号的方向

单块的标签 $r_b=(s,j)$ 和平移 $a_b=(c,z,y,x)$ 唯一确定物理端口位 $u_b=\mathrm{code}(r_b,a_b)$。局部坐标可写为

$$
u_b(v)=\mathrm{mask}(r_b)(v)\oplus c\oplus x v_x\oplus y v_y\oplus z v_z,
$$

编号 $1,3,7$ 依次为从角 $0$ 沿局部 $x,y,z$ 方向的邻角。若 $s=1$，令 $h_i=2$。若 $s=0$，则 $j=0$ 或 $j=i$ 给出 $h_i=4$，其余给出 $h_i=0$。常数位 $c$ 对每条键的两个端点同时翻转。斜率位只翻转对应方向的键积。故单块的十二条键恰给出

$$
\mathrm{boltz}(K,u_b)=e^{K Q(r_b,a_b)},\qquad
Q(r_b,a_b)=(-1)^x h_1+(-1)^y h_3+(-1)^z h_7.
$$

[Slope168.lean](Slope168.lean) 中 row、polar、boltz_code 逐轴证明此式。lifted、fixed 分别处理任意一组局部平移和给定共享原像。from_column 接回双标签列，original 接回原格 $Z$。这些等式都保留实参数 $K$，没有外部温度系数。

## 2　共享原像与匹配平移

令 $X_r=\{u:\mathrm{read}(L,u)=r\}$，$M_r=\mathrm{matching}(L,r)$。当 $L$ 由两层立方拼成、每层各覆盖所有顶点一次时，存在双射

$$
X_r \longleftrightarrow M_r,\qquad
u\longmapsto \bigl(\mathrm{shift}(u\circ L_b)\bigr)_b.
$$

逆向先用 $\mathrm{code}(r_b,a_b)$ 还原每个块，在第一层读取共享自旋，匹配条件保证第二层给出同一读数。因此

$$
Z_r(K)=\sum_{u\in X_r}
  \exp\!\left(K\sum_b Q(r_b,\mathrm{shift}(u\circ L_b))\right)
=\sum_{a\in M_r}\exp\!\left(K\sum_b Q(r_b,a_b)\right).
$$

[Slope168Shared.lean](Slope168Shared.lean) 中 inverse_side、inverse_read 给出双射的两个方向，shared 给出两种求和相等。对不可实现的标签，两边都是空和。对可实现标签，$|X_r|=|M_r|=|C|$，且每项都为正。

## 3　仅保留非零场方向

令 $\pi_r$ 将每块的常数位以及 $h_i=0$ 的斜率位置零，$P_r=\pi_r(M_r)$。$Q(r_b,a_b)$ 不变。若 $a,b,c\in M_r$，则 $a\oplus b\oplus c\in M_r$，因为三份相同的标签代表异或后仍为原代表，匹配约束也保留。取 $a,b$ 分别投到两个指定像，$c\mapsto a\oplus b\oplus c$ 在两个像的原像之间构成双射。因此所有可行像的重数相等。对 $r\in R$，

$$
|P_r|D_r(K)=\sum_{v\in P_r}\exp\!\left(K\sum_b Q(r_b,v_b)\right),\qquad
Z_r(K)=\frac{|C|}{|P_r|}
\sum_{v\in P_r}\exp\!\left(K\sum_b Q(r_b,v_b)\right).
$$

[Slope168Sparse.lean](Slope168Sparse.lean) 中 erase、code_mix、swap_ok、equal_card、grouped、match_card、sparse_column 分别证明抹零、三重异或、匹配封闭、等重、分组、匹配计数及第一条等式。第二条由列的定义与非空性直接得到。只对可实现像求和，不能把各保留斜率自由独立取值。

## 4　稀疏列的物理读数

取任意块集 $A$。块内标签为 $(0,1)$，块外标签为 $(0,6)$。这里 $6$ 是沿圈的端口编号，对应坐标 $(1,0,1)$，在 [Sparse168.py](Sparse168.py) 的坐标二进制编码中写作 $5$。前者只有局部 $x$ 场为 4，后者三场全零。由于前者代表在角 $0,1$ 均取 1，该两角的物理位异或直接读出斜率。由 active_x、silent 和 thin_column 得到

$$
Z_r(K)=\sum_{u\in X_r}
\exp\!\left(4K\sum_{b\in A}(-1)^{u(L_b0)\oplus u(L_b1)}\right).
$$

两端相同给出 $+4K$，不同给出 $-4K$。采用 Grid165.oriented 的 z 选轴时，局部 $x$ 正是物理 $x$。改变选轴应同时置换坐标。此处 Lean 公式适用于任意 $A$，不保证任意 $A$ 都能实现。特定周期几何的可实现集合、斜率秩及其数值实现仍需另证，以上结果未消去全格外层的 $r$ 求和。

三个模块已用 Lean 4.8.0 逐个串行编译通过，未报告警告。列出的 16 条公理检查仅依赖 propext、Classical.choice、Quot.sound。
