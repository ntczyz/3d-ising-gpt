# 角矩阵谱与交叠的递推

沿用 [Bridge156](Bridge156.md) 的物理归一化，$H_n$ 是自由方格核，$L_c(n)$ 是射线权 $W_c$ 的平方根对角阵。对称角矩阵 $S_c(n)=L_c H_n L_c$ 与原 $M_c$ 的各阶迹相等。设 $P_c=\operatorname{diag}_{a,u}\sqrt{V(c,a)}$，$Y=\operatorname{diag}_{a,u}\sqrt{D(a)W_a(u)}$，其中 $u$ 长 $n$。全截面对称传递 $G_n=Y V^{\otimes(n+1)}Y$。由 [Bridge157Grow](Bridge157Grow.lean)，

$$
 S_c(n+1)=P_c G_n\left(\bigoplus_a S_a(n)\right)G_n P_c,\qquad
 (G_{n+1})_{xy}=\sqrt{D(x)D(y)}V(x,y)P_xG_nP_y.
$$

[Bridge157Flip](Bridge157Flip.lean) 给全局自旋同时反号的恒等式。[Bridge157Quarter](Bridge157Quarter.lean) 取 $q_c=D(c)^{1/4}$，$Q_c=q_c S_c$ 后，只需把合同矩阵 $P_cG_n$ 改成 $\sqrt{q_c}P_cG_n\operatorname{diag}_{a,u}(q_a^{-1/2})$。物理配分函数恰为 $C_K\sum_c\operatorname{tr}(Q_c^4)$。$K$ 可为任意实数。

## 基底消去

各旧角的正交本征基记 $R_a$，特征值对角阵为 $\Lambda_a$。令 $R=\bigoplus_aR_a$，存储 $\Omega_n=R^\top G_nR$。因 $P_c$ 与 $R$ 交换，求新块谱只需对下列矩阵作正交对角化，记所求旋转为 $U_c$。

$$
 P_c\Omega_n(\bigoplus_a\Lambda_a)\Omega_nP_c.
$$

新物理基可取 $R U_c$。直接代入 $G_{n+1}$ 的块公式，消去旧基：

$$
 (\Omega_{n+1})_{xy}=
 \sqrt{D(x)D(y)}V(x,y)U_x^\top P_x\Omega_nP_yU_y.
$$

初始单块谱为 $1$，$\Omega_0(x,y)=\sqrt{D(x)D(y)}V(x,y)$。[Bridge157Omega](Bridge157Omega.lean) 证明初始值、旋转后更新和由给定正交对角化得到下一步谱的归纳式。[Bridge157Trace](Bridge157Trace.lean) 与 [Bridge157Quarter](Bridge157Quarter.lean) 接回固定中心质量和总配分函数。Lean 中给定正交对角化是条件，未另行形式化实对称谱定理。交叠矩阵仍有 $|X|^{n+1}$ 行，没有得到固定参数的闭式。
