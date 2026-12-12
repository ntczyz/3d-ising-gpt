# 第 157 轮　带中心权的角谱在最小横截面上的完整分类

## 结论

固定横图为两点单边，正耦合 $K>0$，$t=\tanh K$。对带中心权的直和
$$L_n=\bigoplus_{c\in\{\pm1\}^2} D(c)^{1/4}M_c,\qquad
M_c=\operatorname{diag}(w_c)C_n,\quad D(c)=1+t c_1 c_2,$$
问全部特征值连同重数能否写成 $\Lambda\prod_{j=1}^m r_j^{\epsilon_j}$，每个二值组合 $\epsilon\in\{0,1\}^m$ 各出现一次，允许 $r_j=1$，所有权重为正。

* 对 $n=1$，存在且只存在一个正 $K$ 允许此种分解。取 $q=e^{K/4}$，该值满足 [Words157.residual](Words157.lean) 的 $48$ 次首一整系数多项式 $P(q)=0$，且 $2846/2329\le q\le2279/1865$。
* 与 [Flip157](Flip157.md) 的 $n=2$ 有限域证书合用，排除任何固定 $K>0$ 同时对 $n=1,2$ 的完整谱使用这种独立二值分解。每个半宽的模式参数可以不同。这个结论不排除相互作用的模式、主特征值的独立公式或其他类型的递推。

数值示意为 $q\simeq1.22198369008,\ K\simeq0.80190205501,\ t\simeq0.66509878132$。严格结论使用多项式和有理端点。

## 物理四阶矩阵

令 $u=q^8=e^{2K}$，$t=(u-1)/(u+1)$，$r=t^2(1-t^2)^2/4$，$R=u(u^2-1)^2$。配置按 $++,-+,+-,--$ 编号，$+$ 对应 Lean 中的 false。对 $n=1$，
$$V=(u+1)^{-2}H,\qquad
H=\begin{pmatrix}u^2&u&u&1\\u&u^2&1&u\\u&1&u^2&u\\1&u&u&u^2\end{pmatrix},
\qquad \operatorname{diag}(D)=\frac{2}{u+1}\operatorname{diag}(u,1,1,u).$$
内部只有一个配置待求和，$C_1=V\operatorname{diag}(D)V$。由 [Words157Physical.physical_raw](Words157Physical.lean)，真实 [Corner156.dressed](Corner156.lean) 直接给出
$$M_+=\frac{4u}{(u+1)^8}A,\qquad
A=\operatorname{diag}(u^2,1,1,1)\,H\,\operatorname{diag}(u,1,1,u)\,H,\qquad
M_+/r=A/R.$$
[Words157Matrix.raw_det](Words157Matrix.lean) 以四阶行列式计算 $f_u(x)=\det(xI-A)$。[Words157Quartic](Words157Quartic.lean) 验证
$$f_u(0)=R^4,\qquad f_u(2R)-16 f_u(R/2)=-6u^2(u-1)^9(u+1)^7(u^4+1)<0.$$

以下是将实谱与 Lean 接口相连的书面论证。$M_c$ 与正对角合同下的 $C_1$ 相似，$V$ 可逆而 $D>0$，故所有特征值实且严格正。设 $M_+/r$ 的四个特征值按重数写为 $\exp(a_i-Q)$，其中 $Q=\log q=K/4$。因此
$$f_u(x)=\prod_{i=1}^4(x-R\exp(a_i-Q)).$$
全反号置换保持谱，同号与异号中心的本征值按 [Corner156Cross](Corner156Cross.lean) 的逆关系配对，配对常数是 $r^2$。也可由 [Words157Check.py](Words157Check.py) 的精确符号计算检验另一中心的首一特征多项式等于 $x^4 f_u(R^2/x)/R^4$。对 $L_1$ 除去公共因子 $r(D(+)D(-))^{1/8}$，其中 $D(+)=1+t,\ D(-)=1-t$，再去掉全反号的二重，剩下八个值的对数恰为 $\{\pm a_1,\ldots,\pm a_4\}$。这里用到 $(D(+)/D(-))^{1/8}=q$。

## 三个符号的判据

在全部十六个谱值中，最大值至少二重。独立二值模式中，最大值的重数恰是 $2^j$，其中 $j$ 为平坦模式数，所以若分解存在，可去掉一个平坦模式。反之可补回它。留下八个值恰对应三个符号。对任意三模式取对数并减去均值，得 $\pm x\pm y\pm z$ 的八种组合。选取偶数负号的四个值，总和为零，另四个是相反数。即使出现重复值，按绝对值分组，八值中每组恰有一半进入所选四值，因此能从每个原配对中选取一个代表。

反过来，若所选带符号代表 $i,j,k,l$ 满足 $i+j+k+l=0$，取 $x=(i+j)/2,\ y=(i+k)/2,\ z=(i+l)/2$，即得到三个符号的分解。[Words157Binary.binary_iff](Words157Binary.lean) 机械验证这一线性判据。特别地，未乘 $D(c)^{1/4}$ 的两个中心谱在 $n=1$ 始终可分，因这时四个代表之和由行列式直接给零。

带中心权时，$f_u(0)=R^4$ 迫使 $\sum a_i=4Q>0$。代表全部同号无法平衡。取二正二负则要求某两项之和为 $2Q$，其余两项也为 $2Q$，使 $A/R$ 谱自倒数，违反上面的严格不对称式。因此唯一的可能是三正一负或其整体反号，亦即某 $a_i=2Q$。这等价于 $f_u(qR)=0$。这个从特征多项式分解到三符号判据的全链由 [raw_binary](Words157Matrix.lean) 核验。

## 例外根

[Words157](Words157.lean) 的 factor、eliminate 和 criterion 核验以下消元，其中 $u=q^8$。
$$f_u(qR)=-q^{17}(q-1)(q^8-1)^4(q^8+1)^5(q^9-1)(q^{16}-1)^2\,P(q).$$
$P$ 的完整系数见 [定义](Words157.lean)。[Words157Shift](Words157Shift.lean) 验证 $P(1+x)=x^7 A_0(x)-B_0(x)$，$A_0$ 是正系数 $41$ 次多项式，$B_0$ 是正系数六次多项式。于是 $P(1+x)/x^7$ 对 $x>0$ 严格递增。[Words157Root](Words157Root.lean) 的 order 用交叉乘法证明，bracket 精确检查两端异号，exceptional 证明 $q>1$ 唯一，half 证明 $t=1/2$ 即 $q^8=3$ 不是该根。

七件 Lean 4.8 源码及各同名日志均已编译。主定理使用标准三项公理。尚未在 Lean 中对实谱的存在与重数、三符号和全十六个谱值的组合重标号做端到端封装。$n=2$ 的有限域与代数数约化另见 [Flip157](Flip157.md)。[Words157Check.py](Words157Check.py) 独立按四中心实矩阵做精确符号计算，以 Sturm 计数复核唯一性。[记录](Words157Check.txt) 后半部分是数值示意。例如 $t=1/2$ 时去掉全反号的二重后，第二大乘第三大再除最大约为 $0.03547914$，落在第四与第五大之间，直接展示二值乘积结构的破缺。

