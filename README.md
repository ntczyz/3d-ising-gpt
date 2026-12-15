# 三维 Ising 模型的解析解研究

**简体中文** · [English](README.en.md)　|　[英文预印本](paper/ising3d_distance_gf_zenodo.pdf) · [文献形式化审计](formal-audit/FORMALIZATION_SUMMARY.md) · [失败与修正](docs/FAILURES.md) · [节省推理 token](docs/TOKEN-USE.md) · [复验](#verify) · [逐轮索引](#round-index) · [研究计划](docs/next-187.md)

**截至 2026 年 12 月 13 日，研究记录更新至第 187 轮。** 本项目研究简单立方格上零场、均匀最近邻的铁磁 Ising 模型，目标是寻找全温区的解析解，同时检验哪些数学表示能够描述它。全温闭式仍未得到。现有的排除结果各有适用范围，无法据此断言所有解析解都不存在。

**[第 1–187 轮失败与修正](docs/FAILURES.md)**　哪些猜想已有反例，哪些还缺证明？复盘追踪了小截面的四次方程、共享自旋导致的排序翻转、第 182 轮的分母遗漏，以及 Lean 反复报在第 11 行的原因。

**[924 篇 3D Ising 文献库 Lean 4 形式化审计（`formal-audit/`）](formal-audit/FORMALIZATION_SUMMARY.md)**　对 arXiv 检索与补充汇总的 **924 篇**三维 Ising 文献（甲类声称精确解 18 篇 / 乙类严格结果 47 篇 / 丙类数值与 CFT 859 篇），新增 **90 个独立 Lean 4.8.0 核验模块**（甲类 18/18 + 乙类 47/47 + 丙类核心 CFT/数值 24 篇 + 丙类外部基准总表 1 份），全部 **90/90 编译通过、零 `sorryAx`、仅依赖标准公理**。见[全量审计总览](formal-audit/FORMALIZATION_SUMMARY.md)、[924 篇状态台账](formal-audit/corpus_audit_status.csv)与[批量复核脚本](formal-audit/lean/check_all.ps1)。

## 为什么要研究零距离

取相隔 $n$ 层、位置对齐的两根横键。用 $\varepsilon_n$ 表示第 $n$ 层那根键两端自旋的乘积，$K=\beta J$ 表示无量纲耦合。不同距离的键协方差可以写成下面的母函数。

$$
c_n(K)=\operatorname{Cov}_K(\varepsilon_0,\varepsilon_n),
\qquad G(K,z)=\sum_{n\ge0}c_n(K)z^n .
$$

当 $z=0$ 时，只剩同一根键的方差。由 $\varepsilon_0^2=1$ 得 $G(K,0)=1-u(K)^2$，其中 $u(K)=\langle\varepsilon_0\rangle_K$ 是最近邻相关。若能求出这一项，就能在高温分支上确定 $u$，再求出压强 $p$，即每点对数配分函数。这里利用的是 $p'(K)=3u(K)$ 和 $p(0)=\log 2$。

| 固定的量 | 研究的变量 | 已有结果与缺口 |
| --- | --- | --- |
| $0<K<\infty$ | 距离权重 $z$ | [第 148 轮预印本](paper/ising3d_distance_gf_zenodo.pdf)给出 $G$ 对 $z$ 微分超越的论证。[Lean 定理](DiffTransform148.lean)列出了所需的谱和路径假设。 |
| 超越数 $0<z<1$ | 耦合 $K$ | [第 186 轮](Temperature186.md)在高温区靠近展开点处论证 $G$ 对 $K$ 微分超越。[关键形式步骤](Shell186Order.lean)已用 Lean 核验。 |
| $z=0$ | 耦合 $K$ | [第 187 轮](Resume187.md)得到逐阶恢复公式。$G(K,0)$ 与 $p(K)$ 对 $K$ 是否微分超越仍未解决。 |

这里的**微分超越**指函数与它的有限阶导数之间不存在系数属于指定基域的非零多项式关系。第 186 轮的论证依赖于超越数不会使有理系数非零多项式变为零。取 $z=0$ 时，所有含因子 $z$ 的项都会消失，原论证失效。

### 下一项可以独立核对的计算

令 $t=\tanh K$。[第 187 轮的八阶公式](Recover187.md)给出了零距离系数与九个正距离系数的关系。

$$
[t^8]c_0=24+\sum_{j=1}^{9}(-1)^{j+1}\binom{9}{j}[t^{8+2j}]c_j .
$$

其中 24 来自四点谱带的六个末态，每个首振幅为 2。[有限管传递和立方格圈计数](TestTransfer187.log)给出两个不同的检验。横截面为 $4\times3$ 的无限长管满足该差分关系，左侧为 $-988$。无限立方格的独立圈计数给出 $-1232$，所以右侧九项的加权和应为 $-1256$。**下一步要从无限格直接计算这九项**，再到十阶检验新增的四点修正。

[替代正谱的构造](Match187.md)说明，预先指定的有限阶展开和有限批局部检验仍可能与微分代数的零距离函数相容。该构造没有实现完整的无限格 Gibbs 态。[研究计划](docs/next-187.md)因此优先检验所有距离共同满足的局部条件与温度求导公式。

## 从哪里读起

| 主题 | 主要结果与阅读入口 |
| --- | --- |
| 有限格的精确分解 | [第 169 轮](Resume169.md)将三条边长均为偶数的周期盒化为边长减半的两个模型的乘积之和。共享符号的求和规模仍随体积指数增长。[第 172 轮](Resume172.md)和[第 173 轮](Resume173.md)研究截断主特征向量的代价。 |
| 文献库形式化审计（924 篇） | [`formal-audit/`](formal-audit/FORMALIZATION_SUMMARY.md) 对 18 篇甲类声称精确解、47 篇乙类严格结果与 24 篇丙类核心 CFT/数值文献完成独立 Lean 4.8.0 机证（共 90 模块、零 `sorryAx`），附[全量状态台账](formal-audit/corpus_audit_status.csv)与[分级标准](formal-audit/TIERS.md)。 |
| 反向传递与温度换元 | [逆矩与谱尾](ThermoTail148.md) · [正权级数](ScalarCone148.md) · [有限格复核](ConeCheck148.md) · [三次温度换元](Resume185.md)。目前只控制了换元的前两阶相对修正。 |
| 低温解析支 | 对 $w=e^{-2K}$，[第 130 轮](Resume130.md)给出最近邻相关在 $\lvert w\rvert<1/70$ 内的[收敛解析支](CubicBranch130.lean)。[系数表](BrickLT130.lean)列至 48 阶，[第 131 轮](Resume131.md)的 [Lean 证明](UnionJet131.lean)逐项接到真实模型至 29 阶。 |
| 单个耦合点的定量界 | 在 $K=0.221654626$ 处，[第 27 轮下界](Tube27.md)和[上界](Screw27.md)给出 $0.77749749466378 < p(K) < 0.77904369571431$。这是选定的测试点，临界耦合的精确值仍未知。 |
| 历史候选解 | [候选解中的证明缺口](SolutionHistory84.md) · [文献核查](LiteratureAudit59.md) · [补充核查](HistoricalAudit74.md) · [2026 年 12 月 10 日的文献记录](docs/2026-12-10.md) |

<a id="verify"></a>

## 如何复验

在仓库根目录用 Python 3 运行以下两条命令。离线审计会检查源码哈希、依赖和既有日志，全程无需安装 Lean。

~~~sh
python verify_all.py --audit-only
python verify_rounds.py
~~~

| 审计范围 | 可核对的记录 |
| --- | --- |
| [第 148 轮扩展包](verify_all.py) | [清单](CheckedAll148.json)和[日志](VerifiedAll148.log)覆盖 31 个模块。26 个未使用原生求值，5 个含 `Lean.ofReduceBool`。 |
| [第 149–187 轮](verify_rounds.py) | 39 轮共 651 个目标，含依赖去重后为 663 个本地模块。[第 149–173 轮指南](docs/2026-12-12.md)列出两份涉及原生求值的文件。[第 174–187 轮指南](docs/2026-12-13.md)附[最近两轮重编记录](docs/replay-186-187.log)。 |

要重新编译，请按 [Lean 工具链](lean-toolchain)和 [Mathlib 配置](lakefile.lean)使用 4.8.0。下面分别构建第 148 轮的[无原生求值子集](Ising148Pure.lean)，并在临时目录重编第 187 轮及其依赖。

~~~sh
lake exe cache get
lake build Ising148Pure
lake env python verify_rounds.py --replay 187
~~~

完整的[第 148 轮入口](Ising148All.lean)包含原生求值模块。执行 `python verify_all.py` 会重写该包的清单和日志。Lean 证明的范围以每条定理的假设和结论为准。谱表示、热力学极限和部分格点计数仍有书面推导，独立计算的作用是检验指定实例。

<a id="round-index"></a>

## 逐轮索引

[第 1–132 轮综述](docs/SUMMARY.md) · [时间线](docs/TIMELINE.md) · [证据表](docs/EVIDENCE.md) · [早期复验](docs/REPRODUCE.md) · [早期统计口径](docs/PROVENANCE.md)

展开下列各组可逐轮查阅研究记录、代表性 Lean 源码与验证日志。第 132 轮同时列在早期综述和下表中。

<details>
<summary>第 132–148 轮　低温图族、极点与距离母函数</summary>

| 轮次记录 | 研究内容 | Lean 源码 | 验证日志 |
| --- | --- | --- | --- |
| [第 132 轮](Resume132.md) | 低温分叉与闭环 | [BranchBulk132](BranchBulk132.lean) | [Verify132.log](Verify132.log) |
| [第 133 轮](Resume133.md) | 开放截面的端口矩阵与线性记忆 | [PortHankel133](PortHankel133.lean) | [Verify133.log](Verify133.log) |
| [第 134 轮](Resume134.md) | 轴置换、截面求和与面间返回 | [AxisFold134](AxisFold134.lean) | [Verify134.log](Verify134.log) |
| [第 135 轮](Resume135.md) | 各向同性级数的模幂检验 | [Saturated135](Saturated135.lean) | [Verify135.log](Verify135.log) |
| [第 136 轮](Resume136.md) | 层间传播与两个四键界面 | [DoubleBridge136](DoubleBridge136.lean) | [DoubleBridge136.log](DoubleBridge136.log) |
| [第 137 轮](Resume137.md) | 相邻四键界面的接触项 | [ContactGram137](ContactGram137.lean) | [ContactGram137.log](ContactGram137.log) |
| [第 138 轮](Resume138.md) | 任意柱长的最低横向次数与完美匹配 | [MatchingFace138](MatchingFace138.lean) | [MatchingFace138.log](MatchingFace138.log) |
| [第 139 轮](Resume139.md) | 接缝占用与完整面内四次系数 | [AllSeams139](AllSeams139.lean) | [AllSeams139.log](AllSeams139.log) |
| [第 140 轮](Resume140.md) | 六、八阶留数的端面格点计数 | [DirectCap140](DirectCap140.lean) | [DirectCap140.log](DirectCap140.log) |
| [第 141 轮](Resume141.md) | 把复极点分解到逐条横向格边 | [BondJets141](BondJets141.lean) | [BondJets141.log](BondJets141.log) |
| [第 142 轮](Resume142.md) | 三臂星的对称性与高阶极点 | [StarOrbit142](StarOrbit142.lean) | [StarOrbit142.log](StarOrbit142.log) |
| [第 143 轮](Resume143.md) | 分叉树的连通贡献 | [TreeCumul143](TreeCumul143.lean) | [TreeCumul143.log](TreeCumul143.log) |
| [第 144 轮](Resume144.md) | 平面切割与条带端口递推 | [StripPort144](StripPort144.lean) | [StripPort144.log](StripPort144.log) |
| [第 145 轮](Resume145.md) | 内部端口的四点配对修正 | [PortDefect145](PortDefect145.lean) | [PortDefect145.log](PortDefect145.log) |
| [第 146 轮](Resume146.md) | 完整晶格的四点修正与两线缩放 | [PairFlight146](PairFlight146.lean) | [Verified146.log](Verified146.log) |
| [第 147 轮](Resume147.md) | 固定格边关联的距离递推与传递谱 | [SpectralShape147](SpectralShape147.lean) | [Verified147.log](Verified147.log) |
| [第 148 轮](Resume148.md) | 反向传递、谱逆矩与距离变量的微分排除 | [NoEquation148](NoEquation148.lean) | [Verified148.log](Verified148.log) |

</details>

<details>
<summary>第 149–160 轮　固定截面、主特征向量与角传递</summary>

| 轮次记录 | 研究内容 | Lean 源码 | 验证日志 |
| --- | --- | --- | --- |
| [第 149 轮](Resume149.md) | 固定截面无限长柱的连通相关正和 | [OrbitPhysical149](OrbitPhysical149.lean) | [Verified149.log](Verified149.log) |
| [第 150 轮](Resume150.md) | 逐点首次回返与主特征值误差界 | [ReturnSpectral150](ReturnSpectral150.lean) | [Verified150.log](Verified150.log) |
| [第 151 轮](Resume151.md) | 前缀命中概率的指数尾界 | [Tail151](Tail151.lean) | [Verified151.log](Verified151.log) |
| [第 152 轮](Resume152.md) | 部分消元后主根的上下界 | [PrefixBracket152](PrefixBracket152.lean) | [Verified152.log](Verified152.log) |
| [第 153 轮](Resume153.md) | 借助辅助孤立点重建固定截面的多层分布 | [Solution153](Solution153.lean) | [Verified153.log](Verified153.log) |
| [第 154 轮](Resume154.md) | 自由初态下须保留的行配置数下界 | [Half154](Half154.lean) | [Verified154.log](Verified154.log) |
| [第 155 轮](Resume155.md) | 重建主向量所需的观测数下界 | [Corner155Static](Corner155Static.lean) | [Verified155.log](Verified155.log) |
| [第 156 轮](Resume156.md) | 带中心行的角传递与配分函数求和 | [Corner156Sum](Corner156Sum.lean) | [Verified156.log](Verified156.log) |
| [第 157 轮](Resume157.md) | 从正反传递之和恢复角矩阵 | [Corner157Recover](Corner157Recover.lean) | [Verified157.log](Verified157.log) |
| [第 158 轮](Resume158.md) | 双行截面主态所在的守恒块及其维数 | [Corner158Sector](Corner158Sector.lean) | [Verified158.log](Verified158.log) |
| [第 159 轮](Resume159.md) | 双行角矩阵的非负递推 | [Corner159Positive](Corner159Positive.lean) | [Verified159.log](Verified159.log) |
| [第 160 轮](Resume160.md) | 自由边界长方体的格雷码编码与逐位消元 | [Corner160Box](Corner160Box.lean) | [Verified160.log](Verified160.log) |

</details>

<details>
<summary>第 161–173 轮　圈空间、周期格缩半与模式截断</summary>

| 轮次记录 | 研究内容 | Lean 源码 | 验证日志 |
| --- | --- | --- | --- |
| [第 161 轮](Resume161.md) | 消去点场与圈空间递推 | [Fold161Cycles](Fold161Cycles.lean) | [Verified161.log](Verified161.log) |
| [第 162 轮](Resume162.md) | 非负系数下的正贡献判据 | [Fold162Dual](Fold162Dual.lean) | [Verified162.log](Verified162.log) |
| [第 163 轮](Resume163.md) | 非零温参下同层正贡献分支数的一致性 | [Fold163Tree](Fold163Tree.lean) | [Verified163.log](Verified163.log) |
| [第 164 轮](Resume164.md) | 圈空间跨层计数与局部权重合并 | [Fold164Ledger](Fold164Ledger.lean) | [Verified164.log](Verified164.log) |
| [第 165 轮](Resume165.md) | 周期格逐块选轴与配对递推 | [Gate165Torus](Gate165Torus.lean) | [Verified165.log](Verified165.log) |
| [第 166 轮](Resume166.md) | 三面奇偶标志与特征标消项 | [Gate166Closed](Gate166Closed.lean) | [Verified166.log](Verified166.log) |
| [第 167 轮](Resume167.md) | 从双重求和到严格为正的列权 | [Gate167Column](Gate167Column.lean) | [Verified167.log](Verified167.log) |
| [第 168 轮](Resume168.md) | 固定标志下的六平面传递与环迹 | [Hex168Trace](Hex168Trace.lean) | [Verified168.log](Verified168.log) |
| [第 169 轮](Resume169.md) | 周期格配分函数的半边长递推 | [Coarse169Recur](Coarse169Recur.lean) | [Verified169.log](Verified169.log) |
| [第 170 轮](Resume170.md) | 粗格符号重建的歧义与可求和的一维子族 | [Gram170Lines](Gram170Lines.lean) | [Verified170.log](Verified170.log) |
| [第 171 轮](Resume171.md) | 完整层传递的混合模式与受限截面 | [Modes171Layer](Modes171Layer.lean) | [Verified171.log](Verified171.log) |
| [第 172 轮](Resume172.md) | 删去偶模式后瑞利商严格下降 | [Perron172Delete](Perron172Delete.lean) | [Verified172.log](Verified172.log) |
| [第 173 轮](Resume173.md) | 正主特征向量的偶模式系数下界 | [Ratio173Main](Ratio173Main.lean) | [Verified173.log](Verified173.log) |

</details>

<details>
<summary>第 174–187 轮　温度换元、逆矩与零距离恢复</summary>

| 轮次记录 | 研究内容 | Lean 源码 | 验证日志 |
| --- | --- | --- | --- |
| [第 174 轮](Resume174.md) | 距离按余数分组后的微分代数独立性与前提 | [Stride174Main](Stride174Main.lean) | [Verified174.log](Verified174.log) |
| [第 175 轮](Resume175.md) | 周期盒缩半时奇偶横键的符号与计数 | [Marked175Count](Marked175Count.lean) | [Verified175.log](Verified175.log) |
| [第 176 轮](Resume176.md) | 用整条等距子列恢复相关函数与最近邻能量 | [Recover176Exact](Recover176Exact.lean) | [Verified176.log](Verified176.log) |
| [第 177 轮](Resume177.md) | 单一均匀温度与常数倍缩放的条件性排除 | [Scale177Exclude](Scale177Exclude.lean) | [Verified177.log](Verified177.log) |
| [第 178 轮](Resume178.md) | 距离微分关系对粗格温度的必要条件 | [Speed178Map](Speed178Map.lean) | [Verified178.log](Verified178.log) |
| [第 179 轮](Resume179.md) | 多个高温粗格的限制与有符号链构造 | [Mixed179Signed](Mixed179Signed.lean) | [Verified179.log](Verified179.log) |
| [第 180 轮](Resume180.md) | 由格边确定温度变换与首个遗漏图族 | [Corner180Return](Corner180Return.lean) | [Verified180.log](Verified180.log) |
| [第 181 轮](Resume181.md) | 绕行与共弦双圈的负反馈 | [Return181Chord](Return181Chord.lean) | [Verified181.log](Verified181.log) |
| [第 182 轮](Resume182.md) | 逐层消项与第二次绕行的系数校正 | [Shell182Close](Shell182Close.lean) | [Verified182.log](Verified182.log) |
| [第 183 轮](Resume183.md) | 层号母函数的线性微分方程障碍 | [Shell183Exclude](Shell183Exclude.lean) | [Verified183.log](Verified183.log) |
| [第 184 轮](Resume184.md) | 一次退步的抵消与二次温度换元 | [Shell184Cancel](Shell184Cancel.lean) | [Verified184.log](Verified184.log) |
| [第 185 轮](Resume185.md) | 多四条格边时的三次温度换元 | [Shell185Change](Shell185Change.lean) | [Verified185.log](Verified185.log) |
| [第 186 轮](Resume186.md) | 固定超越距离权重时的温度微分超越论证 | [Shell186Order](Shell186Order.lean) | [Verified186.log](Verified186.log) |
| [第 187 轮](Resume187.md) | 奇偶逆矩首项、替代正谱与零距离恢复 | [Shell187Recover](Shell187Recover.lean) | [Verified187.log](Verified187.log) |

</details>

<details>
<summary>早期材料与补充验证记录</summary>

- 第 1–132 轮可回溯[项目早期记录](RESEARCH-STATE.md)、[形式化缺口](ProofGapIndex39.md)、[低温系数](CubicFirst130.lean)、[多项式排除](GermPoly130.lean)与[第 132 轮重编日志](Verify132.log)。
- 第 133–138 轮有[复核清单](ArchiveVerify133-138.json)和[逐模块日志](ArchiveVerify133-138.log)。第 136 轮另存[首次](Verify136.log)、[补充](Verify136-supplemental.log)和[末批](Verify136-final-modules.log)记录。
- 第 148 轮有[原始推导](Isotropic148.md)、[早期清单](Checked148.json)、[早期审计](Audit148.py)和[复验说明](Resume148.md#复验与接续)。后续扩展覆盖[弱收敛](SampleWeak148.lean)、[路径见证](WitnessPoly148.lean)、[柱极限](CylinderLimit148.lean)、[格点传递](GridTransfer148.lean)及[微分变换](DiffTransform148.lean)。

</details>

## 论文、引用与许可

| 英文稿件 | 文件 |
| --- | --- |
| 固定温度下的距离母函数、逆传递谱尾与正向传递，含作者及 AI 协作说明 | [预印本 PDF](paper/ising3d_distance_gf_zenodo.pdf) · [LaTeX](paper/ising3d_distance_gf_zenodo.tex) |
| 同一研究的另一排版版本 | [PDF](paper/ising3d_distance_gf_paper.pdf) · [LaTeX](paper/ising3d_distance_gf_paper.tex) |
| 第 148 轮论证与源码对照 | [Markdown](paper/round148_paper_en.md) · [PDF](paper/round148_paper_en.pdf) · [LaTeX](paper/round148_paper_en.tex) |

引用预印本及配套形式化成果请参见 [CITATION.cff](CITATION.cff)。引用某轮计算时请注明轮次和提交哈希。仓库代码采用 [MIT 许可证](LICENSE)。上表第一份预印本注明采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。
