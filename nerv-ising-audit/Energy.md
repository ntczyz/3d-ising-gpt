# 四差商外层判据的补证

本附件是基于 [NERV-WMY 的 74685f8 提交](https://github.com/NERV-WMY/ising-cubic-critical-lean/tree/74685f88775d08567d51a38a58a4c99a93553831) 所作的独立推论。下列 ColumnEnergy 命题均为本次新增，不能计入原仓库的 410 个核验目标。符号沿用原版中每个格点的无量纲压强 $p(K,h)$，$K$ 是铁磁耦合，$h$ 是均匀外场。记

$$
R(K,h)=\partial_K^+p(K,h),\qquad
A(K,h)=R(K,h)-R(K,0),\qquad W(K,h)=p(K,h)-p(K,0).
$$

[上游四库核验](README.md) · [补证源码](lean/EnergyFull.lean) · [重放记录](evidence/energy.log) · [独立归档](packages/energy.zip)

## 主结果

对所有 $K>0$ 和 $0\le u\le h$，Lean 定理 ColumnEnergy.energy_increment 给出

$$
\boxed{A(K,h)-A(K,u)\ \ge\
3e^{-12K-2h}\,[p(K,h)-p(K,u)].}
$$

当 $u<h$ 时右端严格为正。于是 $A(K,\cdot)$ 在非负半轴严格递增且 $A(K,h)>0$ 对每个 $h>0$ 成立。取 $u=0$ 得到 $A(K,h)\ge 3e^{-12K-2h}W(K,h)$。在 $0<h\le6$ 上还可把系数换成与外场无关的 $3e^{-12(K+1)}$。

令 $t_m=e^{-m}$，$M_m=1+\lceil 6 e^{2m}\rceil$，$S_M$ 为原有场项目的压强部分和。定义

$$
Q_m(K,h)=\frac{S_{M_m}(K+t_m,h)-S_{M_m}(K,h)
 -S_{M_m}(K+t_m,0)+S_{M_m}(K,0)}{t_m}.
$$

[Columns.lean](lean/Columns.lean) 已证明 $\lim_mQ_m(K,h)=A(K,h)$。现在这个内极限在每个取样正场严格为正。对每个实数 $b$ 和每个 $K>0$，ColumnEnergy.outer_iff 证明

$$
\lim_{h\downarrow0}\frac{\log A(K,h)}{\log h}=b
\quad\Longleftrightarrow\quad
\lim_{j\to\infty}\frac{-\log\bigl(\lim_{m\to\infty}Q_m(K,e^{-j})\bigr)}{j}=b.
$$

该等价式包括 $K=K_c$。它保留先 $m$ 后 $j$ 的顺序，并未改成对角序列。它保证网格判据足够，仍未证明存在满足判据的 $b$。[后续补证](Patch229.md)在 $b$ 存在时给出 $b<u_{\rm exp}$，仍需逐项验证观测量的匹配假设。上式中的 $u$ 是较小的外场，和专栏中的压强增量指数 $u_{\rm exp}$ 无关。

## 证明如何回到真实格点

1. [EnergyFlip.lean](lean/EnergyFlip.lean)。 周期边长 $N\ge3$。只翻转原点自旋。每个方向有一条入边和一条出边，总共六条键，每条自旋乘积最多改变 2，场项至多损失 $2h$。翻转后的权重至少是原权重的 $r(K,h)=e^{-12K-2h}$ 倍。利用翻转双射配对，得到每个原点出边 $e$ 的 $1-\langle\sigma_0\sigma_e\rangle\ge r(K,h)$。
2. [EnergyForce.lean](lean/EnergyForce.lean)。 复用 [原作者的周期格磁化耦合导数](https://github.com/NERV-WMY/ising-cubic-critical-lean/blob/74685f88775d08567d51a38a58a4c99a93553831/Switch/Torus.lean#L225-L236) 及 [有限图自旋对协方差不等式](https://github.com/NERV-WMY/ising-cubic-critical-lean/blob/74685f88775d08567d51a38a58a4c99a93553831/Switch/Monotone.lean#L13-L20)。全部边的贡献非负。只保留三个出边，每条端点的贡献由平移对称性写成 $m_N(K,h)(1-\langle\sigma_0\sigma_e\rangle)$，因此 $\partial_K m_N\ge3r(K,h)m_N$。没有假设临界标度律。
3. [EnergyScale.lean](lean/EnergyScale.lean)。 对 $0<K\le L$，先在耦合区间 $[K,L]$ 用导数比较，再在外场区间 $[u,h]$ 作同样比较。记 $\Delta p_N(J)=p_N(J,h)-p_N(J,u)$。所得有限体不等式为 $3r(L,h)(L-K)\Delta p_N(K)\le \Delta p_N(L)-\Delta p_N(K)$。导数比较只用到区间内部的正场，端点允许 $u=0$。
4. [EnergyLimit.lean](lean/EnergyLimit.lean)。 固定 $K,L,u,h$，先对四个压强值取热力学极限。再令 $L=K+t$，除以 $t>0$，利用 [原有的右导数极限](https://github.com/NERV-WMY/ising-cubic-critical-lean/blob/74685f88775d08567d51a38a58a4c99a93553831/Critical/Energy.lean#L67-L85) 令 $t\downarrow0$。整个过程没有将有限体导数与体极限交换。原有 secant_mono、secant_pos 和 pressure_gain 给出压强对非负场的严格增长，继而得到能量增量严格增长。
5. [EnergyFull.lean](lean/EnergyFull.lean)。 把上述正性和单调性代入 Columns.lean 的外层判据。还给出了临界耦合处与压强增量斜率检验合并的 coupled_at_onset。

## 验证层次与复跑

此包需配合[四库核验包](packages/upstream.zip)和[专栏补证包](packages/columns.zip) 使用。在全新临时目录按这两包的说明取得相同源码、数学库和本机重建对象后，保留原始证据日志在别处，执行以下命令。

~~~powershell
python -B -X utf8 energy_build.py EnergyFlip EnergyForce EnergyScale EnergyLimit EnergyFull
python -B -X utf8 energy_replay.py
~~~

Lean 4.33.1 使用 --trust=0，所有警告按错误处理。数学库聚合导入沿用先前核验的 479 条导入选集。Batteries 的 open private 只用于引用原作者在模块内定义的有限格对象和已证明定理。独立的空内核重放逐项检查它们在最终数学项中的实际依赖。没有改动原始仓库，也没有把证明项流本身添加成公理。

### 实际重放记录

21 项新增目标可达 51,058 个声明。先读取作者的 Switch 及其依赖、前一附件的 Columns 和本次五个新模块，得到本地声明 858 项，另外直接使用外部声明 2,221 项。此前由完整 Mathlib 提取的外部依赖池缺 4 个直接声明。CompleteEnergy.lean 从原始官方模块取得它们和所需依赖，最终外部声明共 50,200 项。Split.EnergyReplay.log 记录从空内核重放成功。21 个目标的类型与证明值一致，只出现 propext、Classical.choice、Quot.sound。未引入额外证明公理。

### 在已有的源码构建环境中读取

五份 Lean 源码按 EnergyFlip、EnergyForce、EnergyScale、EnergyLimit、EnergyFull 的顺序依赖。最后一份还引用独立附件的 Columns.lean。可在包含原库 Switch、匹配的 Batteries 与 Mathlib 的 Lean 4.33.1 环境中，将这六份本地 Lean 文件放在新的独立目录，保持它们的模块名，用编译器按依赖顺序检查。本文所述本机检查使用上面的实测脚本。此处的新增目标不依赖大型 CLMX437 证明流中的临界指数定理。
