# 三维 Ising 模型解析解攻坚（GPT-6.2 × Lean 4.8）

**2026-12-13 新增第 174–187 轮**　[第 186 轮](Temperature186.md)给出固定超越数 $0<z<1$ 时，横键协方差母函数 $G(K,z)$ 关于温度参数 $K$ 微分超越的高温论证。[第 187 轮](Resume187.md)检验了为什么这一步不能直接推到 $z=0$，并给出[用正距离数据逐阶恢复零距离的公式](Recover187.md)。这些结果有分段 Lean 核验，仍有书面证明待审。三维 Ising 模型的完整解析解与体压强的微分超越性均未解决。

[本次结果与复验](docs/2026-12-13.md) · [接下来的研究方向](docs/next-187.md) · [第 132–187 轮索引](#round-index) · [批量复验](verify_rounds.py) · [最新验证记录](Verified187.log)

**2026-12-12 新增第 149–173 轮**　[第 169 轮](Resume169.md)将有限周期格的配分函数精确化为两个半边长模型的乘积之和，仍需对指数多个共享符号代表求和。[第 172 轮](Resume172.md)证明删去任一指定偶模式会使试探向量的瑞利商严格下降，[第 173 轮](Resume173.md)给出保留温参 $K$ 的系数下界。无限三维模型的通用闭式仍未获得。

[研究路线与证明范围](docs/2026-12-12.md) · [第 173 轮验证记录](Verified173.log)

**2026-12-12 更新**　[第 148 轮](Resume148.md) 研究固定 $K>0$ 时两根对齐横键的能量协方差。通过反向传递和棋盘配置，给出[距离母函数对 $z$ 微分超越的证明草稿](Isotropic148.md)。[Lean 主定理](NoEquation148.lean) 已在文中列出的有限谱与路径等假设下通过验证。晶格到这些假设仍有书面步骤。这一结论不决定体压强对温度的微分性质，完整三维解析解仍待求得。

[谱尾与体压强](ThermoTail148.md) · [全温度实轴上的收敛级数](ScalarCone148.md) · [有限格点独立复核](ConeCheck148.md) · [验证记录](Verified148.log)

**2026-12-12 形式化桥接、零依赖复验与论文整理**　在第 148 轮基础上新增 **5 个纯内核 Lean 4.8.0 桥接模块**（[SampleWeak148.lean](SampleWeak148.lean)、[WitnessPoly148.lean](WitnessPoly148.lean)、[CylinderLimit148.lean](CylinderLimit148.lean)、[GridTransfer148.lean](GridTransfer148.lean)、[DiffTransform148.lean](DiffTransform148.lean)，共 2,315 行、22 条导出定理，零 `sorry`、零警告、零 `native_decide`），将 Part I 的主定理直接推进至任意非零复系数常微分方程多项式排除（`DiffTransform148.no_complex_ode_samples`），并补齐跨平台无本地路径依赖的标准 Lake / Python 复验入口（[Ising148Pure.lean](Ising148Pure.lean)、[Ising148All.lean](Ising148All.lean)、[verify_all.py](verify_all.py)、[CheckedAll148.json](CheckedAll148.json)、[VerifiedAll148.log](VerifiedAll148.log)）。任何终端可执行 `lake exe cache get && lake build Ising148Pure`、`python verify_all.py` 或无 Lean 离线审计 `python verify_all.py --audit-only`。

标准学术期刊格式论文（脱离内部轮次编号，完整 35 篇文献证明链条引用）：[编译 PDF](paper/ising3d_distance_gf_paper.pdf) · [LaTeX 源码](paper/ising3d_distance_gf_paper.tex)

Zenodo 合规投稿版（人类责任作者署名 + COPE/DataCite 规范 AI 贡献披露 + CC BY 4.0）：[编译 PDF](paper/ising3d_distance_gf_zenodo.pdf) · [LaTeX 源码](paper/ising3d_distance_gf_zenodo.tex) · [LICENSE](LICENSE) · [CITATION.cff](CITATION.cff)

第 148 轮全库溯源与验证对照版：[Markdown 版](paper/round148_paper_en.md) · [LaTeX 源码](paper/round148_paper_en.tex) · [编译 PDF](paper/round148_paper_en.pdf)

**2026-12-10 更新**　已补齐第 133–138 轮归档。下方索引可逐轮查阅第 132–147 轮的说明、Lean 源码和验证记录。完整三维解析解仍待求得。[当日文献进展与结果索引](docs/2026-12-10.md)

> 一个“没有解出最终答案”的研究档案：本机 Codex Desktop 中的 **GPT-6.2 Astra** 在约 31 小时内完成了 **132 轮**人机协作研究，把“三维简单立方 Ising 模型解析解”从一句口号推进成了可审计、可复现、带严格数值夹界和大量受控不可能性结果的问题地图。

**结论先行：没有找到全温解析解；也没有证明“不存在”（该命题必须先限定函数类）。** 但项目留下了几类可以独立检验的硬结果：临界点附近约 **0.2%** 宽度的严格数值夹界、低温端 $\vert w\vert<1/70$ 的解析支与 48 阶系数、若干可精确求和的无限族、以及多项“在指定表示类内不可能”的定理。

---

<a id="round-index"></a>

## 第 132–187 轮索引

点击轮次可读当轮问题、结果与证明范围。每行列出一份代表性 Lean 源码及相应的验证记录。

| 轮次记录 | 研究内容 | Lean 源码 | 验证记录 |
|---|---|---|---|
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

第 149–187 轮共 651 个 Lean 目标，含依赖去重后为 663 个本地模块。运行 `python verify_rounds.py` 可离线核对 39 轮记录。分批复验、原生求值与证明范围见[第 149–173 轮指南](docs/2026-12-12.md)和[第 174–187 轮指南](docs/2026-12-13.md)。

第 148 轮有 23 个 Lean 模块和 1 个旧轮依赖。[源码与编译清单](Checked148.json)记录输入哈希。运行 `python Audit148.py` 核对源码及记录，重新编译见[复验说明](Resume148.md#复验与接续)。

[第 133–138 轮归档复核清单](ArchiveVerify133-138.json)列出 63 个目标模块及 52 个旧轮依赖的源码 SHA-256 和重新编译结果，并附有[逐模块编译日志](ArchiveVerify133-138.log)。第 136 轮另有[首次编译记录](Verify136.log)、[补充模块记录](Verify136-supplemental.log)和[末批记录](Verify136-final-modules.log)。下文的时间和文件统计沿用首次发布时的第 1–132 轮口径。

---

## 30 秒读懂

| 问题 | 回答 |
|---|---|
| 三维 Ising 解析解找到了吗？ | **没有。** 全温闭式、临界指数、严格 $K_c$ 都没有解决。 |
| 证明“不存在解析解”了吗？ | **没有。** 不限定函数类时这句话不是良定义命题；项目只证了若干类特定障碍。 |
| 那这 132 轮做了什么？ | 建立了 Lean 4.8 形式化底座；得到严格数值夹界、低温解析支、精确子族求和、文献否证和可复现的验证流水线。 |
| 最硬的定量结果是什么？ | 在 $K^*=0.221654626$ 处，$0.77749749466378 < p(K^*) < 0.77904369571431$；夹宽 $1.5462\times10^{-3}$，约为中心值的 **0.199%**。 |
| 最硬的解析结果是什么？ | 低温变量 $w=e^{-2K}$ 下，$\vert w\vert<1/70$ 时最近邻相关有收敛解析支；系数算到 48 阶，且有严格尾界。 |
| 这些结果能直接升级为“解析解”吗？ | 不能。低温支离临界点约一个数量级；数值夹界只针对一个十进温度点。 |

---

## 这个仓库是什么 / 不是什么

**是：**

- 一份完整的研究过程档案：746 个 Lean 文件、325 个 Python 脚本、312 份轮次记录与证明说明；
- 一份系统总结：`docs/SUMMARY.md` 按“贡献—证据—边界”组织，而不是按 132 轮流水账；
- 一份证据索引：`docs/EVIDENCE.md` 把每个关键主张映射到具体文件、定理名和验证等级；
- 一套可复核的工程：`Verify132.log`、`Replay131.py`、364 个本地 checkpoint（未上传）和 SHA-256 回读记录。

**不是：**

- 不是“AI 解决了三维 Ising 模型”的新闻稿；
- 不是同行评审论文；
- 不是端到端 Lean 形式化的物理学定理（大量物理极限、GKS/DSS 输入、文献引用仍是纸面论证）；
- 不是对“所有解析解不存在”的证明。

---

## 核心数字

| 项目 | 数值 |
|---|---|
| 执行时间 | 2026-11-26 20:44 → 2026-11-28 04:05（香港时间），约 **31 小时 21 分** |
| 研究轮次 | **132** 轮（编号 1–132） |
| 人类指令 / 任务回合 / 助手回复 | **87** / **138** / **429** |
| 上下文压缩 | **19** 次 |
| Token 总量 | 约 **6.233×10⁸**（含缓存输入；输出约 2.05×10⁶） |
| 原始项目文件 | **1,473**（不含 `checkpoints/`、`__pycache__/`） |
| Lean | **746** 个文件、**61,899** 行、约 **4,437** 条 `theorem`/`example` 声明 |
| Python | **325** 个文件、**19,051** 行 |
| 原始 Markdown | **312** 个文件、**10,340** 行（另有本仓库新增的 `README.md` + 5 份 `docs/`） |
| 本地归档 | **364** 个 ZIP、约 **794 MB**（未上传，见 `.gitignore`） |
| 最近一次全量重编 | 第 132 轮：**65** 个目标、**223/223** 个本地模块通过；第 131 轮：**83** 个目标、**199/199** 个模块通过 |
| 低温解析半径 | $\vert w\vert<1/70$，即 $K>\tfrac12\ln 70\approx2.12425$（约 $T<0.104\,T_c$） |
| 低温系数 | $1-C(w)=\sum a_j w^j$ 算到 **48 阶**；$a_{48}=-70354044348$ |

---

## 目录导航

| 文档 | 内容 |
|---|---|
| **[docs/SUMMARY.md](docs/SUMMARY.md)** | **主文档**：系统总结 GPT 的贡献、方法、硬结果、边界与评估 |
| [docs/EVIDENCE.md](docs/EVIDENCE.md) | 关键主张 → 文件/定理/验证等级 → 注意事项 |
| [docs/TIMELINE.md](docs/TIMELINE.md) | 132 轮的主题分期、数值夹界演进和关键转向 |
| [docs/REPRODUCE.md](docs/REPRODUCE.md) | 工具链、目录、复现命令、已知问题 |
| [docs/PROVENANCE.md](docs/PROVENANCE.md) | 会话元数据、模型标识、token 用量、文件统计 |
| [RESEARCH-STATE.md](RESEARCH-STATE.md) | 第 1–44 轮的原始长期状态记录（项目自带的“记忆文件”） |
| [SolutionHistory84.md](SolutionHistory84.md) | 历史候选解与可复核断点（第 84 轮） |
| [LiteratureAudit59.md](LiteratureAudit59.md) | 截至 2026-11-27 的文献审计（第 59 轮） |
| [ProofGapIndex39.md](ProofGapIndex39.md) | 81 个文件、383 行的“形式化缺口索引” |
| [Verify132.log](Verify132.log) | 第 132 轮 223 个模块的逐文件 SHA-256 与公理审计 |

---

## 三条最值得先看的结果

### 1. 严格数值夹界（第 27 轮）

在蒙特卡洛临界点 $K^*=0.221654626$（仅作为十进测试点，**不是**严格 $K_c$）：

$$
0.77749749466378 \;<\; p(K^*) \;<\; 0.77904369571431,
\qquad p(K)=\lim_{\Lambda\uparrow\mathbb Z^3}\frac{\log Z_\Lambda}{\vert\Lambda\vert}.
$$

- 下界：有限因果过去 + 逐柱接键 + GKS 比较；24 柱管，区间算术向外取整；
- 上界：螺旋商格 / 周期管上的 Perron 根；二重覆盖给 $p\le\log\rho(T)$；
- 夹宽 $0.0015462$，约为 $p$ 的 **0.199%**；
- Lean 验证代数与传播不等式；GKS、热力学极限和浮点执行分别属于纸面/程序证据。

来源：[Tube27.md](Tube27.md)、[Screw27.md](Screw27.md)。

### 2. 低温解析支（第 130–131 轮）

令 $w=e^{-2K}$，$C(w)$ 为无限自由态中一条指定最近邻键的两点相关。项目证明：

- $C(w)=1-\sum_{j\ge1}a_jw^j$ 在 $\vert w\vert<1/70$ 内绝对收敛且解析；
- 系数算到 48 阶，$a_{48}=-70354044348$，并与 Bhanot–Creutz–Lacki 1992 的表独立核对；
- 48 阶截断的严格尾界 $\le \frac{2}{25}(70\vert w\vert)^{50}$；
- 对所有 $0<w\le1$，有全温点态下界
$$
1-C(w)\;\ge\;\frac{4w^6}{1+2w^6+w^{10}};
$$
- 不存在非零多项式 $P(w,C)$ 使 $P(w,C(w))\equiv0$，只要 $\deg_w P\le5$（对 $C$ 的次数不限）；也不存在总次数 $\le8$ 的非零关系。**这不是超越性证明**，更高次关系仍未排除。

来源：[Resume130.md](Resume130.md)、[Resume131.md](Resume131.md)、[CubicFirst130.lean](CubicFirst130.lean)、[GermPoly130.lean](GermPoly130.lean)。

### 3. 文献审计：几个“候选解”究竟断在哪

项目不是只做正向推导，还系统核对了历史上的候选解。代表性结论（均有原文/评论链接与本地 Lean 证书）：

- **Lou–Wu 2000**：分扇区投影的主根归属未证；式 (115)/(118) 的三阶系数 $-8$ 与 $-12$ 已互相矛盾；式 (119)–(120) 的 $\Phi(x)$ 更像按已知系数反推的修正。不能视为完成的主根解。
- **Degang Zhang 2021**：式 (16)→(17) 把带中间自旋串的算符与无串算符等同；各向同性第四阶系数候选给 $-3$，精确值为 $+3$（三个方向的单位方格）。`Historical59.lean` 与 `History84.lean` 给出有限维算符反例和级数判据。
- **Zhi-Dong Zhang 2007**：原文以猜想提出额外维旋转与方向权重；Perk 指出 Jordan–Wigner 对应的具体代数问题；高温解析性要求同一物理量的系数必须匹配。
- **Maddox 1952 / Das 1970**：历史记录与级数检验判否；未取得可逐行核对的全文，因此只能作“输出层面”的诊断。
- **正确的精确表示但未完成**：Regge–Zecchina 的 Pfaffian 和（$4^g$ 项，亏格随体积增长）、Loebl 的行列式/Pfaffian 期望、Grassmann 图展开、扭曲四面体方程、畴壁超额面积分层。它们的缺口是“求和/重求和/全局谱”，不是“写不出有限公式”。

来源：[SolutionHistory84.md](SolutionHistory84.md)、[LiteratureAudit59.md](LiteratureAudit59.md)、[HistoricalAudit74.md](HistoricalAudit74.md)。

---

## 验证与复现

- Lean 工具链：`leanprover/lean4:v4.8.0` + `mathlib v4.8.0`（见 [lean-toolchain](lean-toolchain)、[lakefile.lean](lakefile.lean)）。
- 第 132 轮独立重编：65 个本轮目标、**223/223** 个本地模块通过，逐文件 SHA-256 和公理依赖见 [Verify132.log](Verify132.log)。
- 复现入口：[docs/REPRODUCE.md](docs/REPRODUCE.md)。注意 `Replay131.py` 里的 Lean/mathlib 路径是本机绝对路径，换机后需要改。
- `native_decide` 的定理会引入 `Lean.ofReduceBool`；公理审计在日志中单列，不能与纯内核证明混为一谈。

---

## 边界声明（请先读）

1. **没有解析解。** 没有全温闭式，没有严格 $K_c$，没有临界指数。
2. **没有“不存在”定理。** 只有对特定表示类/特定递推阶数/特定消元顺序的障碍。
3. **数值夹界只对一个十进温度点。** 不是对 $K$ 一致的夹界，也不是 $K_c$ 的证明。
4. **Lean 覆盖的是代数/组合/有限证书。** 物理极限、GKS/DSS、文献输入多为纸面论证；每个文件都标了范围。
5. **48 阶不是历史纪录。** 项目只声明“独立算到并核对”，不声明文献首创。
6. **优先权未系统检索。** 这是一个研究档案，不是论文；引用具体结果前请先核对原始文件与文献。

---

## 引用

如果这个仓库对你有帮助，请引用仓库 URL 和 commit：

```text
Zhang Jinxi (ntczyz) and Codex/GPT-6.2 Astra.
3D Ising Model Exact-Solution Attack: A 132-Round Research Archive.
GitHub: https://github.com/ntczyz/3d-ising-gpt
```

仓库暂未附开源许可证；如需复用代码或数据，请先联系仓库所有者。

---

## 一句话

> 它没有交出“那个公式”。它交出的是：**哪些路走不通、为什么走不通、剩下的路需要证明什么，以及一套能检查这些说法的机器。**
