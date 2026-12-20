# 三维 Ising 模型的解析解研究

**简体中文** · [English](README.en.md)　|　[英文预印本](paper/ising3d_distance_gf_zenodo.pdf) · [文献形式化审计](formal-audit/FORMALIZATION_SUMMARY.md) · [失败与修正](docs/FAILURES.md) · [节省推理 token](docs/TOKEN-USE.md) · [复验](#verify) · [逐轮索引](#round-index) · [最终轮 228](final-round-228/README.md) · [NERV-WMY 复核](nerv-ising-audit/README.md)

## NERV-WMY 的三维 Ising 模型 Lean 复核

**2026 年 12 月 20 日。** [独立复核目录](nerv-ising-audit/README.md)按固定提交核对 NERV-WMY 的零场压强、实外场、有限配分函数和临界行为四个仓库。四组所选目标均已从空内核重放。原作者的有序侧磁化指数 $\beta$ 与本仓库[第 229 轮的临界等温指数 $\delta$ 补证](nerv-ising-audit/Patch229.md)分开列出。[复验步骤](nerv-ising-audit/Reproduce.md) · [English](nerv-ising-audit/README.en.md)

## 最终轮 228　独立核验三维 Ising 模型的算术级数解

**2026 年 12 月 19 日。** 本项目研究简单立方格上的均匀最近邻铁磁 Ising 模型。我们从周期立方格的配分函数出发，在 Lean 4 中独立证明了 Li 等人手稿定理 5.3 和 6.1 的压强级数。它保留耦合 $K\ge0$ 和任意实均匀外场 $h$，每阶系数由有限格点计算确定。绝对收敛和一致截断误差界覆盖零场与临界温度。

[中文核验报告](final-round-228/README.md) · [English](final-round-228/README.en.md) · [推导与假设](final-round-228/Derivation.md) · [数值复核](final-round-228/Numerics.md) · [复验步骤](final-round-228/Reproduce.md)

这里的精确解采用收敛级数形式。零场的 Onsager 型有限闭式和温度变量的一般微分超越性问题仍然开放。[压强主定理](final-round-228/IsingPressure.lean)只要求实参数与 $K\ge0$。[临界点的收敛定理](final-round-228/IsingCritical.lean)还需正临界耦合、定量尖锐性和亚临界响应界。本目录是本项目的独立核验，未复跑原作者声称的全部 Lean 证明。

## 第 213–227 轮

[第 213–227 轮导读](docs/2026-12-17.md) · [本次审计](docs/checks-2026-12-17/rounds-213-227.log) · [第 227 轮 Lean](proof227/Endpoint227.lean) · [公理记录](proof227/Verified227.log)

**保留温度的级数。** [第 213 轮](proof213/Sparse.md)将负自旋数与边界键数编码为可单独读回的整数位，配合稀疏切面生成关于 $x=e^{-4K}$ 的高场系数表。[第 214 轮](proof214/Boundary.md)从压强误差的首项读出自发磁化。[第 225 轮](proof225/Certificate.md)用同一张表恢复最近邻相关，给出全温绝对收敛级数和可检查的截断条件。其他条件自旋分布仍需要额外系数。随附示例只含八阶输入。

**从实际格边得到的 Lean 定理。** [第 223 轮](proof223/Field.md)比较任意实方向的方差。[第 226 轮](proof226/Mass.md)和[第 227 轮](proof227/Bound.md)在任意偶边长三维周期格上，对 $K,h>0$、$L_Ku=Kq\,u$、$0\le q\le4$，证明

$$
 q\,\operatorname{Var}_{K,h}\!\left(\sum_i u_i\sigma_i\right)\le 5\sum_i u_i^2.
$$

[无限格撤场推导](proof226/Capacity.md)还需处理热力学极限和谱积分。它把第 224 轮的常数 243 改进到 5。[小格反例](proof226/Check226.log)说明为什么两个结论的适用范围必须分开。这些结果没有给出指定临界点的指数或全温闭式。

### 前次进展　高温级数的算术降维

[第 212 轮](proof212/Plane.md)把约化每点配分函数模 4 时剩余的单圈贡献降到二维方格。令 $z=\tanh K$，$G_3=\exp F_3$，其中 $F_3$ 是扣除 $\log 2+3\log\cosh K$ 的每点压强。研究稿得到高温原点的逐系数同余

$$
G_3(z)\equiv\frac{1+z^2}{1-z^2}(1+z)^3
\Phi_3\!\left(\frac{\sqrt z}{1+z}\right)\pmod4 .
$$

$\Phi_3$ 只用立方格自由游走的返回数。该式确定每个温度阶的部分二进制位，直接改成模 8 会在三阶失败，首个偶数阶失败在四阶。格点对应和热力学极限仍有纸笔步骤。[Lean 证明的假设](proof212/Bridge212.lean)与[范围说明](proof212/Plane.md)应对照阅读。

- [第 210 轮](proof210/Contact.md)给出有限自旋乘积的高温展开与显式尾界，保证范围为 $|z|\le 1/20$。
- [第 209 轮](proof209/Return.md)与[第 212 轮](proof212/Plane.md)两条公式在共同精度下核对至 1024 阶。独立文献表只覆盖到 46 阶。[运行代码](proof212/Additional212.py) · [原始输出](docs/checks-209-212.log)
- [第 188–212 轮导读](docs/2026-12-16.md) · [第 1–227 轮逐轮入口](research/ROUNDS.md) · [主题与已知障碍](research/TOPICS.md) · [重复方法复核](research/METHODS-203.md)

**[第 1–187 轮失败与修正](docs/FAILURES.md)**　哪些猜想已有反例，哪些还缺证明？复盘追踪了小截面的四次方程、共享自旋导致的排序翻转、第 182 轮的分母遗漏，以及 Lean 反复报在第 11 行的原因。

**[924 篇 3D Ising 文献库 Lean 4 形式化审计（`formal-audit/`）](formal-audit/FORMALIZATION_SUMMARY.md)**　对 arXiv 检索与补充汇总的 **924 篇**三维 Ising 文献（甲类声称精确解 18 篇 / 乙类严格结果 47 篇 / 丙类数值与 CFT 859 篇），新增 **90 个独立 Lean 4.8.0 核验模块**（甲类 18/18 + 乙类 47/47 + 丙类核心 CFT/数值 24 篇 + 丙类外部基准总表 1 份），全部 **90/90 编译通过、零 `sorryAx`、仅依赖标准公理**。见[全量审计总览](formal-audit/FORMALIZATION_SUMMARY.md)、[924 篇状态台账](formal-audit/corpus_audit_status.csv)与[批量复核脚本](formal-audit/lean/check_all.ps1)。

## 为什么要研究零距离

取相隔 $n$ 层、位置对齐的两根横键。用 $\varepsilon_n$ 表示第 $n$ 层那根键两端自旋的乘积，$K=\beta J$ 表示无量纲耦合。不同距离的键协方差可以写成下面的母函数。

$$
c_n(K)=\operatorname{Cov}_K(\varepsilon_0,\varepsilon_n),
\qquad G(K,\xi)=\sum_{n\ge0}c_n(K)\,\xi^n .
$$

当 $\xi=0$ 时，只剩同一根键的方差。由 $\varepsilon_0^2=1$ 得 $G(K,0)=1-u(K)^2$，其中 $u(K)=\langle\varepsilon_0\rangle_K$ 是最近邻相关。若能求出这一项，就能在高温分支上确定 $u$，再求出压强 $p$，即每点对数配分函数。这里利用的是 $p'(K)=3u(K)$ 和 $p(0)=\log 2$。

| 固定的量 | 研究的变量 | 已有结果与缺口 |
| --- | --- | --- |
| $0<K<\infty$ | 距离权重 $\xi$ | [第 148 轮预印本](paper/ising3d_distance_gf_zenodo.pdf)给出 $G$ 对 $\xi$ 微分超越的论证。[Lean 定理](DiffTransform148.lean)列出了所需的谱和路径假设。 |
| 超越数 $0<\xi<1$ | 耦合 $K$ | [第 186 轮](Temperature186.md)在高温区靠近展开点处论证 $G$ 对 $K$ 微分超越。[关键形式步骤](Shell186Order.lean)已用 Lean 核验。 |
| $\xi=0$ | 耦合 $K$ | [第 187 轮](Resume187.md)得到逐阶恢复公式。$G(K,0)$ 与 $p(K)$ 对 $K$ 是否微分超越仍未解决。 |

这里的**微分超越**指函数与它的有限阶导数之间不存在系数属于指定基域的非零多项式关系。第 186 轮的论证依赖于超越数不会使有理系数非零多项式变为零。取 $\xi=0$ 时，所有含因子 $\xi$ 的项都会消失，原论证失效。

### 第 187 轮提出的检验已完成

[第 188 轮](Resume188.md)按[第 187 轮的八阶公式](Recover187.md)所需，独立算出无限立方格的九个正距离系数。八阶的加权和为 $-1256$，加上四点谱带的修正 $24$ 得 $-1232$，与[直接圈枚举](Loop188.md)一致。十阶修正为 $Q_{2,1}(n)=168n^2+568n+776$，其中 $776$ 来自两个局部二点系数和真实格点几何。[距离差分表](Distance188.md) · [Lean 验证](One188.lean)

[第 187 轮的替代正谱](Match187.md)仍限制着这条路线。有限阶匹配没有确定无限格 Gibbs 态。[当时的计划](docs/next-187.md)保留作历史对照。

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

**最终轮单独复验。** 在仓库根目录运行 `python -B -X utf8 final-round-228/Run228.py --files-only` 可离线核对第 228 轮。重编译两份合并证明或 47 个模块，请按[最终轮复验步骤](final-round-228/Reproduce.md)操作。以下旧版命令覆盖到第 227 轮。

在仓库根目录用 Python 3 运行以下两条命令。离线审计会检查源码哈希、依赖和既有日志，全程无需安装 Lean。

~~~sh
python verify_all.py --audit-only
python verify_rounds.py
~~~

| 审计范围 | 可核对的记录 |
| --- | --- |
| [第 148 轮扩展包](verify_all.py) | [清单](CheckedAll148.json)和[日志](VerifiedAll148.log)覆盖 31 个模块。26 个未使用原生求值，5 个含 `Lean.ofReduceBool`。 |
| [第 149–187 轮](verify_rounds.py) | 39 轮共 651 个目标，含依赖去重后为 663 个本地模块。[第 149–173 轮指南](docs/2026-12-12.md)列出两份涉及原生求值的文件。[第 174–187 轮指南](docs/2026-12-13.md)附[最近两轮重编记录](docs/replay-186-187.log)。 |
| [第 188–212 轮](docs/2026-12-16.md) | 25 轮、26 套清单、298 个 Lean 目标，含依赖共 339 份不同源码。第 194 轮有[原包](Checked194.json)和[增补](proof194/Checked194.json)。[选定轮次重新编译记录](docs/replay-194-210-212.log) |
| [第 213–227 轮](docs/2026-12-17.md) | 15 轮、15 套清单、174 个 Lean 目标，含依赖共 210 份不同源码。[离线审计](docs/checks-2026-12-17/rounds-213-227.log) · [第 227 轮重编](docs/checks-2026-12-17/replay-227.log) |

要重新编译，请按 [Lean 工具链](lean-toolchain)和 [Mathlib 配置](lakefile.lean)使用 4.8.0。以下示例构建[第 148 轮无原生求值子集](Ising148Pure.lean)，再将第 194 轮的两个包和第 210–212、227 轮连同依赖复制到临时目录重编。

~~~sh
lake exe cache get
lake build Ising148Pure
lake env python verify_rounds.py --replay 194 210 211 212 227
~~~

可在 `verify_rounds.py` 后列出第 149–227 轮中的任意轮号。省略轮号会审计全部 79 轮，共 80 套清单、1123 个目标和 1173 份不同源码。`--replay` 不会修改归档记录。

完整的[第 148 轮入口](Ising148All.lean)包含原生求值模块。执行 `python verify_all.py` 会重写该包的清单和日志。Lean 证明的范围以每条定理的假设和结论为准。谱表示、热力学极限和部分格点计数仍有书面推导，独立计算的作用是检验指定实例。

<a id="round-index"></a>

## 逐轮索引

**[最终轮 228　算术级数的独立核验](final-round-228/README.md)** · [压强证明](final-round-228/IsingPressure.lean) · [磁化与临界点](final-round-228/IsingCritical.lean) · [逐模块日志](final-round-228/modules/Verified228.log)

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
<summary>第 188–194 轮　四点修正、任意维和复温度</summary>

| 轮次记录 | 研究内容 | Lean 源码 | 清单 | 日志 |
| --- | --- | --- | --- | --- |
| [第 188 轮](Resume188.md) | 九个正距离系数与四点带的十阶修正 776 | [One188](One188.lean) | [JSON](Checked188.json) | [日志](Verified188.log) |
| [第 189 轮](Resume189.md) | 四点带的下一阶与平面缺陷核 | [Defect189](Defect189.lean) | [JSON](Checked189.json) | [日志](Verified189.log) |
| [第 190 轮](Resume190.md) | 任意维的级数与三维特化 | [Dimension190](Dimension190.lean) | [JSON](Checked190.json) | [日志](Verified190.log) |
| [第 191 轮](Resume191.md) | 同终点行走与修正项 | [Green191](Green191.lean) | [JSON](Checked191.json) | [日志](Verified191.log) |
| [第 192 轮](Resume192.md) | 高场展开、占据率反演与零场极限 | [Bracket192](Bracket192.lean) | [JSON](Checked192.json) | [日志](Verified192.log) |
| [第 193 轮](Resume193.md) | 算术张量、复温度与八阶系数 | [Scale193](Scale193.lean) | [JSON](Checked193.json) | [日志](Verified193.log) |
| [第 194 轮](Resume194.md) | 数字递推、代数选根与体对角线结构因子 | [Wound194](Wound194.lean) | [JSON](Checked194.json) | [日志](Verified194.log) |
| [第 194 轮增补](proof194/Chart.md) | 增补　投影中的非零温度算符 | [Apply194](proof194/Apply194.lean) | [JSON](proof194/Checked194.json) | [日志](proof194/Verified194.log) |

</details>

<details>
<summary>第 195–205 轮　零场相关、显式误差和低温混合导数</summary>

| 轮次记录 | 研究内容 | Lean 源码 | 清单 | 日志 |
| --- | --- | --- | --- | --- |
| [第 195 轮](proof195/Euler.md) | 欧拉方程的首项消去与投影 | [Assemble195](proof195/Assemble195.lean) | [JSON](proof195/Checked195.json) | [日志](proof195/Verified195.log) |
| [第 196 轮](proof196/Sech.md) | 零场有限自旋相关的温度多项式 | [Abel196](proof196/Abel196.lean) | [JSON](proof196/Checked196.json) | [日志](proof196/Verified196.log) |
| [第 197 轮](proof197/Log.md) | 对数换元下的绝对收敛与尾项 | [Tail197](proof197/Tail197.lean) | [JSON](proof197/Checked197.json) | [日志](proof197/Verified197.log) |
| [第 198 轮](proof198/Lock.md) | 非均匀耦合、删键与锁键比较 | [Cut198](proof198/Cut198.lean) | [JSON](proof198/Checked198.json) | [日志](proof198/Verified198.log) |
| [第 199 轮](proof199/Moments.md) | 留数判据的反例与链上的系数符号 | [Obstruction199](proof199/Obstruction199.lean) | [JSON](proof199/Checked199.json) | [日志](proof199/Verified199.log) |
| [第 200 轮](proof200/Rails.md) | 带相关端点的多重回路传递 | [Rails200](proof200/Rails200.lean) | [JSON](proof200/Checked200.json) | [日志](proof200/Verified200.log) |
| [第 201 轮](proof201/Modulus.md) | 零场局部联合分布的误差与温度连续性 | [Modulus201](proof201/Modulus201.lean) | [JSON](proof201/Checked201.json) | [日志](proof201/Verified201.log) |
| [第 202 轮](proof202/Fejer.md) | 高场系数的 Fejér 求和与最近邻相关 | [Kernel202](proof202/Kernel202.lean) | [JSON](proof202/Checked202.json) | [日志](proof202/Verified202.log) |
| [第 203 轮](proof203/Quenched.md) | 重叠图案与局部自旋相关的误差 | [Quenched203](proof203/Quenched203.lean) | [JSON](proof203/Checked203.json) | [日志](proof203/Verified203.log) |
| [第 204 轮](proof204/Rim.md) | 低温双变量压强的混合导数 | [Mixed204](proof204/Mixed204.lean) | [JSON](proof204/Checked204.json) | [日志](proof204/Verified204.log) |

</details>

<details>
<summary>第 206–212 轮　等耦合高温级数和算术降维</summary>

| 轮次记录 | 研究内容 | Lean 源码 | 清单 | 日志 |
| --- | --- | --- | --- | --- |
| [第 205 轮](proof205/Stacks.md) | 固定纵向权重的多层余项 | [Remainder205](proof205/Remainder205.lean) | [JSON](proof205/Checked205.json) | [日志](proof205/Verified205.log) |
| [第 206 轮](proof206/Cubic.md) | 等耦合高温模二导数空间的三次增长 | [Cost206](proof206/Cost206.lean) | [JSON](proof206/Checked206.json) | [日志](proof206/Verified206.log) |
| [第 207 轮](proof207/Joint.md) | 配分函数、导数和压强的条件性代数独立 | [Five207](proof207/Five207.lean) | [JSON](proof207/Checked207.json) | [日志](proof207/Verified207.log) |
| [第 208 轮](proof208/Saturation.md) | 能量高位与有限扩张判据 | [First208](proof208/First208.lean) | [JSON](proof208/Checked208.json) | [日志](proof208/Verified208.log) |
| [第 209 轮](proof209/Return.md) | 最近邻相关模 16 与偏轴返回 | [Readout209](proof209/Readout209.lean) | [JSON](proof209/Checked209.json) | [日志](proof209/Verified209.log) |
| [第 210 轮](proof210/Contact.md) | 有限自旋组的高温常数项展开与余项 | [History210](proof210/History210.lean) | [JSON](proof210/Checked210.json) | [日志](proof210/Verified210.log) |
| [第 211 轮](proof211/Ghost.md) | 温度子列的精度与逆向恢复 | [Inverse211](proof211/Inverse211.lean) | [JSON](proof211/Checked211.json) | [日志](proof211/Verified211.log) |
| [第 212 轮](proof212/Plane.md) | 单圈降维与三维配分函数模 4 | [Bridge212](proof212/Bridge212.lean) | [JSON](proof212/Checked212.json) | [日志](proof212/Verified212.log) |

</details>

<details>
<summary>第 213–222 轮　全温级数、累积量和条件端口</summary>

| 轮次记录 | 研究内容 | Lean 源码 | 清单 | 日志 |
| --- | --- | --- | --- | --- |
| [第 213 轮](proof213/Sparse.md) | 带权对角值、无进位计数和稀疏切面 | [Carry213](proof213/Carry213.lean) | [JSON](proof213/Checked213.json) | [日志](proof213/Verified213.log) |
| [第 214 轮](proof214/Boundary.md) | 由压强误差的首项提取自发磁化 | [Result214](proof214/Result214.lean) | [JSON](proof214/Checked214.json) | [日志](proof214/Verified214.log) |
| [第 215 轮](proof215/Pinned.md) | 正钉点的一致恢复与转弯路径 | [Condition215](proof215/Condition215.lean) | [JSON](proof215/Checked215.json) | [日志](proof215/Verified215.log) |
| [第 216 轮](proof216/Orders.md) | 任意点数的自旋乘积与首个几何修正 | [Dimer216](proof216/Dimer216.lean) | [JSON](proof216/Checked216.json) | [日志](proof216/Verified216.log) |
| [第 217 轮](proof217/Squeeze.md) | 自由盒下界与全温有理级数 | [Certificate217](proof217/Certificate217.lean) | [JSON](proof217/Checked217.json) | [日志](proof217/Verified217.log) |
| [第 218 轮](proof218/Cumulant.md) | 零场累积量整除与模幂接缝 | [Close218](proof218/Close218.lean) | [JSON](proof218/Checked218.json) | [日志](proof218/Verified218.log) |
| [第 219 轮](proof219/Ports.md) | 相同耦合的边子图能传递多少位 | [Capacity219](proof219/Capacity219.lean) | [JSON](proof219/Checked219.json) | [日志](proof219/Verified219.log) |
| [第 220 轮](proof220/Conditional.md) | 完整晶格的条件矩与解析唯一性 | [Germ220](proof220/Germ220.lean) | [JSON](proof220/Checked220.json) | [日志](proof220/Verified220.log) |
| [第 221 轮](proof221/Interior.md) | 条件矩的内点与精度代价 | [Packing221](proof221/Packing221.lean) | [JSON](proof221/Checked221.json) | [日志](proof221/Verified221.log) |
| [第 222 轮](proof222/Rays.md) | 两条条件直链填补一条链的间隙 | [Bridge222](proof222/Bridge222.lean) | [JSON](proof222/Checked222.json) | [日志](proof222/Verified222.log) |

</details>

<details>
<summary>第 223–227 轮　外场协方差、单表递推与三维方差界</summary>

| 轮次记录 | 研究内容 | Lean 源码 | 清单 | 日志 |
| --- | --- | --- | --- | --- |
| [第 223 轮](proof223/Field.md) | 外场给出全协方差矩阵序 | [Fields223](proof223/Fields223.lean) | [JSON](proof223/Checked223.json) | [日志](proof223/Verified223.log) |
| [第 224 轮](proof224/Bridge.md) | 从单键到全温撤场的六次矩界 | [Power224](proof224/Power224.lean) | [JSON](proof224/Checked224.json) | [日志](proof224/Verified224.log) |
| [第 225 轮](proof225/Certificate.md) | 高场单表的邻点递推与绝对尾 | [Stop225](proof225/Stop225.lean) | [JSON](proof225/Checked225.json) | [日志](proof225/Verified225.log) |
| [第 226 轮](proof226/Capacity.md) | 三维带质量方差界与无限体撤场常数 5 | [Torus226](proof226/Torus226.lean) | [JSON](proof226/Checked226.json) | [日志](proof226/Verified226.log) |
| [第 227 轮](proof227/Bound.md) | 从有限删键到偶周期三维格的低频方差 | [Endpoint227](proof227/Endpoint227.lean) | [JSON](proof227/Checked227.json) | [日志](proof227/Verified227.log) |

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
