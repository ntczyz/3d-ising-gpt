# 第 189 轮独立文献核查与下一轮建议

香港时间 2026 年 12 月 15 日 12 时 33 分。比较基准为 12 月 13 日。对象为简单立方格、零场、均匀最近邻三维 Ising 模型。查阅了 arXiv 的记录与正文、INSPIRE、Hexagon 和 GitHub 公开索引。未检出只表示上述公开渠道暂未定位到。

## 哪些结果发生了变化

**本次核实的一项新增代码进展是三维临界四阶累积量的条件形式证明。** Tzu Chen Huang 的 [Hexagon 预印本](https://hexagonmath.org/2612.01421v1) 发表于 12 月 12 日，原注仅链接部分 Lean 证明。香港时间 12 月 14 日 06 时 36 分的 [GitHub 提交 9684183](https://github.com/tzu-chen/ising-fourth-cumulant/commit/96841832012377d913a7efc64ff3b40469050c57) 补上通向定理 1.2 的推导。[最终声明](https://github.com/tzu-chen/ising-fourth-cumulant/blob/96841832012377d913a7efc64ff3b40469050c57/lean/HigherVoa/Ising/Conclusion.lean#L825-L834) 显式要求空间比较、次临界传递矩和滑动上界三项输入。它讨论临界四阶累积量的界，无法直接给出本项目按传递特征值首阶划分的四点谱带。该库使用 [Lean 4.35.0](https://github.com/tzu-chen/ising-fourth-cumulant/blob/96841832012377d913a7efc64ff3b40469050c57/lean/README.md)，与本地 4.8.0 有版本差异。本次核对了源码与提交记录，未在本机编译外部仓库。

**Li 等人的续篇仍待公开核验。** [arXiv:2612.02396](https://arxiv.org/abs/2612.02396) 的提交记录只列 12 月 1 日 v1。[第 5.3 节](https://arxiv.org/html/2612.02396v1#S5.SS3) 和[第 81 条文献](https://arxiv.org/html/2612.02396v1#bib.bib81) 仍将算术构造列为待发表。用续篇完整题名、四位作者联名、编号和 MerLean 交叉搜索，尚未找到可独立核验的续篇正文或作者对应的 Lean 源码包。[首篇引言](https://arxiv.org/html/2612.02396v1#S1) 声明其形式化排除了式 (3.12) 的低阶系数枚举及说明段落。[MerLean 框架](https://github.com/MerLeanProver/MerLean) 本身不能替代论文证明文件。首篇没有排除所有各向同性解析表示。

## 与 DS 目录的差量

只读抽查 DS 的 `corpus_classified.json`。共 924 条，甲 18、乙 47、丙 859，`published` 最大值为 12 月 10 日，不能覆盖其后的 GitHub 变化。本次重点复核四条索引。

| 条目 | 对下一步的作用 |
|---|---|
| [Li 等 2612.02396](https://arxiv.org/abs/2612.02396)，乙 | 区分各向异性多变量排除与各向同性压力问题。只取一个外圈的根式和不与其定理冲突。 |
| [Tu 2611.37518](https://arxiv.org/html/2611.37518v1#A3)，乙 | 附录 C 用不相交支撑的对易子消失和独立边变量的平方零截断筛选最短连通源。多两步时有重边，直接截成平方零会漏项。可先保留目标重数后截断。 |
| [Zhang 2110.11233](https://arxiv.org/abs/2110.11233)，甲 | 自称用螺旋边界得到精确解。建议先逐有限截面对比算子关系和高温系数。 |
| [Perk 2202.03136](https://arxiv.org/abs/2202.03136)，甲 | 这是对上一项的反驳与答复，建议同案归档。甲类计数不能等同于独立精确解数。 |

另有相邻工作 [Amoiner 的单层间系数项目](https://github.com/Amoiner/ising-overlap-poles/blob/f4227df4964b332df2c206e92f63160f93756357/lean/IsingDfinite/CubicIsingComplete.lean) 于香港 12 月 11 日前后已有 Lean 代码。它针对各向异性独立变量，早于本次对比基准。固定单个层间次数的极点不能直接搬到均匀耦合的对角线上。

## 最值得先试的局部消项

对于上一轮二维协方差矩阵的元素，记 $G_{ij}=\langle\sigma_i\sigma_j\rangle$。采用 [Meeting.lean 的定义](https://github.com/tzu-chen/ising-fourth-cumulant/blob/96841832012377d913a7efc64ff3b40469050c57/lean/HigherVoa/Ising/Meeting.lean#L279-L319)，有
$$
C_{ab,il}=G_{ai}G_{bl}+G_{al}G_{bi}-2J_4(a,b,i,l).
$$
[Exposure.lean](https://github.com/tzu-chen/ising-fourth-cumulant/blob/96841832012377d913a7efc64ff3b40469050c57/lean/HigherVoa/Ising/Exposure.lean#L681-L705) 的 `dcMean_loss` 将 $J_4$ 写成移除源所在分量后 $G_{il}$ 的加权损失，`twoVisit_eq` 还保留损失平方。双流和的分母是无源和的平方，不可忽略源权归一化。

下面三条是据此为本项目推导的有限支撑公式，供主进程检验。它们不声称已被外部论文或本轮 Lean 逐条证明。

1. 两个掩码共享叶点 $s$ 时，$\sigma_s^2=1$ 直接给 $C_{sb,sl}=G_{bl}-G_{sb}G_{sl}$。叶点不再孤立时，保留的乘积就是第一项修正。
2. 自由树上四个不同标点的最小连通子树中，删边后若标点分成 $1|3$ 则记一次，若分成 $2|2$ 则记两次，$J_4=\prod_e t_e^{m_e}$。理由是四点函数只保留奇割。树上不同 $2|2$ 割给同一配对，三种配对中一项恰抵四点函数，其余两项都是上述积。没有 $2|2$ 割时三种配对给相同值，公式仍成立。
3. 无其他边的单环上，按四个标点的环序把四段边权积记为 $a,b,c,d$，令 $P=abcd$。由两条候选弧及偶图分母得 $G_{12}=(a+bcd)/(1+P)$、$G_{1234}=(ac+bd)/(1+P)$，其余二点类推。代入得到
$$
J_4=\frac{ac(b^2+d^2)+bd(a^2+c^2)}{(1+P)^2}.
$$
分子是依次去掉一段弧所得四个树项之和。四边等权 $w$ 时，$J_4=4w^4/(1+w^4)^2$，首次偏离四个树项之和为 $-8w^8$。独立复核时，对长度 4、6、8 的环令第 $j$ 条边 $t_j=j/11$，$j$ 从 1 起。将所有自旋配置按 $\prod(1+t_e\sigma_i\sigma_j)$ 求和，对所有四点子集共 86 例作有理数比较，均通过。

建议先在完整二维相关因子里按共享点、树、单环拆分，单独保留跨越不同因子的重边及多环项。单环分母回绕的成本必须按该因子的剩余次数核对。单个 $C$ 的局部消项不足以保证矩阵幂或全三维谱带闭合。
