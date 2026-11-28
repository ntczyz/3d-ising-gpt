# 第 27 轮：沿重整化群文献反推消项条件

目标是均匀、零场、最近邻简单立方 Ising 模型的无限体压力。继 RGTree24，本轮重点追问某项在迭代后究竟去了哪里。最直接的实例来自三梳：对一条具有固定对称轴的真实条带，改变边界坐标后，逐柱归一化产生的所有阶数都可以合并成一个端点项。

## 三梳上的全阶抵消

沿用 FKThree23 的均匀三梳，令 $t=\tanh K, a=t^2, D=a+2a^2$。空扇区质量 $u$ 和其余扇区总质量 $v$ 的一步更新为 $(u+av,3a^2u+Dv)$。对 $K>0$，归一化坐标 $x=v/u$ 的更新是分式线性函数。设

\[
r_\pm=\frac{D-1\pm\sqrt{(D-1)^2+12a^3}}{2a},\qquad
\lambda_\pm=1+a r_\pm .
\]

从不动点方程可得 $v'-r u'=(D-ar)(v-ru)$。取负根 $r_-$ 时，乘子恰好等于主特征值 $\lambda_+$。连续迭代 $n$ 柱得到

\[
\frac1n\log\frac{u_n}{u_0}
=\log\lambda_+ + \frac1n\log\frac{x_0-r_-}{x_n-r_-}.
\]

对 $u_0>0, v_0\ge0$，有 $r_-<0$，且 $x_{n+1}$ 是 $3a^2$ 和 $D/a$ 的加权平均，所以末项对固定 $K$ 为 $O(1/n)$。这是每柱真空质量的指数增长率；沿用条带配分函数时还需恢复原来提出的公共因子。Lean 逐柱验证了线性恒等式，归纳到任意 $n$，并验证交比公式。根的符号、取对数和端点有界性由上面的实数推导给出。截面固定，$n$ 是长度。关于改变对称轴的排列障碍见同轮 FK27Windows。

## 原始文献中的三种消项及本地检验

1. **匹配低阶矩。** Brydges–Slade 的局部化算子从相互作用中抽取和低阶测试函数配对相同的局部多项式，后续估计控制余项。系列第三篇借助二阶截断期望得到扰动更新，第五篇另行控制非扰动坐标。本轮的有限类比是将位置 $x_i$ 上的权重 $w_i$ 压缩到三个节点。令 $M_j=\sum_i w_i x_i^j$，在 $-1,0,1$ 分别放置 $(M_2-M_1)/2,M_0-M_2,(M_2+M_1)/2$，对任意二次以下测试多项式配对完全相等。新权重可以有符号。Lean 的 `localMoments` 验证有限恒等式；把它用于三维临界递推还需要给测试空间之外的分量建立估计。[局部化](https://arxiv.org/abs/1403.7253) · [扰动分析](https://arxiv.org/abs/1403.7252) · [单步非扰动分析](https://arxiv.org/abs/1403.7256)

2. **用坐标变换消单项式。** Raju 等研究连续 RG 流的正规形及共振；Meurice 在 Dyson 层级模型高温 RG 中考察分母为零时分子是否也消失，包含到七阶的检验。这里采用离散步进。若 $x'=\alpha x, y'=\beta y, g'=\tau g+c x^p y^q+e$，定义 $d=\tau-\alpha^p\beta^q$。当 $d\ne0$，新坐标 $h=g+(c/d)x^py^q$ 满足 $h'=\tau h+e$。当 $d=0$，同次坐标平移无法改变该系数。若有恒等式 $c=dk$，直接使用 $k$ 就可以穿过共振点。真实输入也会产生反馈：取 $p=2,q=0,x'=\alpha x+u$，额外漏项精确等于 $(c/d)u(2\alpha x+u)$。以上四种情形都在本地形式化；简单立方模型尚需建立对应的坐标和一致余项界。[Raju 等](https://doi.org/10.1103/PhysRevX.9.021014) · [Meurice](https://arxiv.org/abs/cond-mat/0312188)

3. **连通扣除。** Fernández–Procacci 使用 Penrose 树图恒等式组织截断系数，并对活动度提出定量收敛条件。Dousse–Féray 给出 Ising 累积量在若干强场、高温、低温区间的树衰减估计。同样的扣除可以在简单立方格一个孤立方形面上逐项检验：枚举 16 个边子集，空源权 $1+t^4$，指定单边两端作源的权 $t+t^3$，四角作源的权 $2t^2$。两条对边的键能协方差因此等于 $t^2(1-t^2)^2/(1+t^4)^2$，在 $0<t<1$ 严格为正。枚举与协方差通分后的分子恒等式均经 Lean 验证。要从这一步推出三维临界自由能界，还须控制任意尺度上幸存连通图的总权。[Fernández–Procacci](https://arxiv.org/abs/math-ph/0605041) · [Dousse–Féray](https://arxiv.org/abs/1610.05082)

## Lean 证明来源与范围

第三方工程 **balaban-lean** 固定在提交 `493e9eb97292ebf6070c1c217a09bcf1adc23857`。其 `MayerSupport.lean` 中的 `mayerGenK_eq_zero_of_not_isAnimal` 将基本聚合物支持连通的假设传到 Mayer 项；`Ursell.lean` 的 `ursell_insert_rec` 按删去指定顶点后产生的连通分量递推硬核不相容图的带符号连通生成子图和。本轮逐项阅读了固定版本源码，未在本机重建第三方依赖或审计整个工程。该工程的物理目标为低温 O(N) 模型的 Balaban 方法。[项目说明](https://github.com/scottnarmstrong/balaban-lean/tree/493e9eb97292ebf6070c1c217a09bcf1adc23857) · [连通支持](https://github.com/scottnarmstrong/balaban-lean/blob/493e9eb97292ebf6070c1c217a09bcf1adc23857/Balaban/Polymer/MayerSupport.lean) · [Ursell 递推](https://github.com/scottnarmstrong/balaban-lean/blob/493e9eb97292ebf6070c1c217a09bcf1adc23857/Balaban/Polymer/Ursell.lean)

本轮新写的 `RGTree27.lean` 在本机 Lean 4.8.0 和 mathlib 4.8.0 下独立检查通过；有限枚举使用 `native_decide`。全阶三梳例子给出了逆向选择分割的检验：求每个允许柱更新的共同正左特征坐标，检查边界量是否可以逐步望远镜求和。若没有共同线性坐标，同轮 FK27Windows 的等频反例可以检验试图只保留短窗口频率的替代方案。这条正规形路线尚未给出无限三维体压力的解析式。混合八面体外推的临界误差幂次来自本轮独立几何论证，见 Octa27.md。

