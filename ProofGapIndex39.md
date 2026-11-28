# 历史形式化缺口原文索引

按文件及行号回到原论证。关键词命中也可能是已解决事项的历史状态或数学开放问题；本索引不是失败运行日志。排除本轮生成的审计与报告，避免自我引用。

## AllWidth36.md

- L21　Jet36.md 写明物理谱投影、截断阶数与书面解析论证。

## Bands34.md

- L33　这给出了任意宽度的障碍，但尚未限制只求单个主根、非线性递推或特殊函数解。
- L33　此推论中有关谱测度和矩量的部分为书面证明。

## CausalClosure18.md

- L36　CausalClosure18.lean 中 weightedSource 在任意有限自旋配置集上验证未归一化更新，sourceInsert 验证比值，jointInsert 验证同起点的抵消；verticalOdd、verticalEven 验证竖键传播的奇、偶单点因子。

## Center33.md

- L36　对于只沿自由初态的特殊轨道，这个反例排除的是已明确定义的重构，无权排除某个尚未发现的五参数自由轨道公式。

## Collective38.md

- L32　The analytic passage to the eigenvector, Fourier diagonalization, variational argument and interpretation of the combinatorial certificate are mathematical proofs above, not full Lean formalizations.

## connected-seam.md

- L33　晶格局部识别、GKS/FKG、Perron 收敛和临界磁化定理为上述物理论证的外部输入。

## ContactGas5.md

- L13　ContactGas5.py 独立枚举短环和 30 种动物，核对每种冲突数均不超过上述纸面界。
- L15　冲突分量计数、随机次序、体积极限为纸面证明，有限枚举在 Python 独立运行。

## CriticalShell27.md

- L15　文中几何、概率与极限论证为书面推导，CriticalShell27.lean 实跑的是整数取整、立方权重比和稳定模的全尺度强归纳。

## Crossing32.md

- L13　使用文献的交换公式及真空和比较的这段是书面论证；两层3×3的全温结论另有完全独立的 Lean 多项式证书。

## CubeBasis.md

- L7　由二项式展开在 0≤t<1 可还原原变量不等式；这一变量代换解释属于纸面，立方源占用计数和系数正性已由 Lean 实跑。
- L13　秩、陪集提取和无限体积极限在此作纸面推导。

## DiamondTube6.md

- L14　几何双覆盖到体积极限为纸面应用。

## EvenComponents.md

- L16　连通分解、几何切盒与取极限为纸面论证；文件还核验了盒内键数的简单上界和夹逼所需的序关系。

## FaceProjection.md

- L83　| 每个面上的辅助符号总和 | Lean 已验证，任意有限面集 | 单一不匹配面的整项为零，全部匹配时未归一化总和为 \(2^{\#P}\) |
- L87　| 相邻外壳、允许自交的带和复杂边界 | 尚未将整个曲面积分形式化 | 对自交保留 (3.18) 的负号，对周期盒同时跟踪绕圈或曲面拓扑扇区 |

## Feedback35.md

- L35　解析隐函数图表及正交谱投影的桥接为本页书面证明。

## GlideTube10.md

- L17　Lean 核验整数几何与绕距，整数谱不等式由 GlideTube10.py 核验，覆盖到体压力为纸面推导。

## Grouped21.md

- L25　GKS 与第19轮无限切缝极限仍为纸面输入；本轮没有引入临界一臂衰减假设。

## Hidden31.md

- L42　每对可见端另需两条穿层键，故行列式首项为 (binom(2L,L)^2−1)t^(4L+4)，此为最短路计数的书面推导。

## Infrared20.md

- L12　以无限单切缝过去为终止图，把六个外箱面的所有跨界键、以及盒内尚未打开的至多两张正交切面的跨面键的耦合降为零。

## Jet36.md

- L41　有限谱投影的隐函数构造、由图表到 Gram 投影的解析拼接，以及符号边组和自旋表示的对应均在本页和 Feedback35.md 中书面给出。
- L47　实际振幅 8/(1+x) 是全部缺陷族合成的结果，尚未把该振幅全部定位到这个特定的二态块。

## Jet37.md

- L13　有限维实谱图表的解析构造及其与 u 的联系沿用 Feedback35.md、Jet36.md 中的书面证明；未将从哈密顿量到全部级数的过程合成单条 Lean 定理。
- L40　需要排除尚未计算的 ε⁴ 和 ε⁵ 系数对行列式的影响。
- L44　Jet37Budget.lean 验证这些归纳用的不等式；整条有序词的任意阶生成归纳为这里的书面证明。

## Joined28.md

- L3　本轮推进第27轮书面 5/3 次估计的形式化，不改变前一轮上下界数值。
- L22　对这些事实本轮沿用前轮书面证明，没有将它们加入 Lean 环境作为无条件公理。

## Joint36.md

- L15　转动某个外部输入自旋，仅使边界一个独立内自旋的输入权比乘 q 或 q⁻¹。
- L17　Joint36.ratio_commutes、diagonal_rigidity、fields_separate、peel 核验关键代数步骤；块分解与张量积对物理 M 的对应为本段书面论证。
- L23　每遇一个尚未归组的点，枚举其所有候选搭档（含自己），并即时检验它与每个已完成组之间的边数。

## LatticeShapeSurvey.md

- L16　外部七个计数尚未经本项目 Lean 或独立枚举核验。

## LocalFeedback35.md

- L32　有限谱投影到 u₀,u₁,u₂ 的解析桥与从各个形式引理接合到物理结论见 Feedback35.md 和本文，未包装为一条从哈密顿量起步的 Lean 总定理。

## LowBand35.md

- L21　有限维解析简单根、投影及矩阵展开为本页书面论证。

## MarkedMatchgate15.md

- L3　平面片内的次序适配标准平面 matchgate 定理，可用 Pfaffian 收缩；此处使用外部定理，未将整个平面张量网定理重新形式化。
- L7　该二项随机支配为附加纸面推导，不改变计算包含许多标记时的成本。

## Mirror37.md

- L29　此论证引用的正矩阵定理、以及换基离散恒等式拼接到谱半径的最终步骤为书面证明。
- L44　任意尺寸分类的换位、孔路径与染色论证依托上述局部 Lean 引理，其余组合论拼接为书面证明。

## MixedAccounting29.md

- L4　**周期计数的书面接合。
- L10　用周期平面全体跨键与 Lean 中真实有限键集之间的双射替换 area_identity 的基数前提，仍需形式化。

## Octa25.md

- L27　这是书面几何估计；它保守覆盖三种盒和两种操作。
- L43　几何计数、正负耦合、无限极限和保守常数是书面推导，没有在 Lean 中端到端形式化。

## Octa26.md

- L29　使用的 GKS、DSS、红外界、条件独立及几何求和在本文给出，未端到端形式化。

## Octa27.md

- L7　尚未数值优化 C。
- L56　GKS、DSS、Lebowitz、红外界、无限棱柱耗尽及渐近计数在上文书面推导，完整三维物理定理未端到端形式化。

## OctaObstruction.md

- L29　几何匹配的构造、两半模型的识别及体积渐近在本文纸面说明；上述 Lean 文件没有直接从格点定义形式化整个渐近结论。

## OctaSurface23.md

- L42　概率耦合、面密度极限、壳层插入与尺度递推取极限是上述纸面证明，未端到端形式化。

## OctaTilt25.md

- L7　OctaTilt25.lean 验证了温度参数上的比较多项式、严格正性和单调代入，物理图和变分原理是上述书面证明。

## OctaTwist23.md

- L13　Walsh 内积、切口删键和热力学解释为上面的纸面论证。

## Pair32.md

- L38　对任意 n,W 的扭接配置与矩阵积的对应，以及有限域判据、特化、次数域塔的应用为本文书面证明。

## partition-trials.md

- L37　原始文献、其他模型的边界与迁移条件见 partition-literature.md；未另列 Lean 文件的短算例是纸面推导。

## PartitionAudit21.md

- L5　| 分割或方法 | 有记录的检验 | 尚未解决或未检查 |
- L12　见 Surface19.md、Infrared20.md、winding-and-pei-audit.md | 绕圈与插键是不同方法；本地独立证明尚未给每个指定尺度的临界 1+δ。
- L16　| Hamilton 三回路、可积 BCC 参数、四面体方程、量子切片 | Hamilton 记录包含文献几何与完整胶合恒等式；BCC 检查简单谱参数的小截面；特定原始张量的四面体方程有独立 Lean 矩阵元反例；量子法测试最小不交换块 | Hamilton 作者的形式化当时未在本地重跑。

## PartitionClassification.md

- L51　本综述整理其适用范围，未将七轮的组合推导整体形式化。

## PartitionDesign-handoff.md

- L5　三条方格链、t=9/41 的两个正转移矩阵，其主根各自都在有理数域上不可约16次；模素数运算与秩由 Lean 验证，Dedekind 与 Galois 群 S₁₆ 的完整推论写明为纸面证明。

## PartitionDesign11.md

- L9　这个构造保留任意外场下半密度精确消元与界面记忆控制，尚未表明非周期词比周期词更接近真正体压力。

## PartitionDesign14.md

- L16　上段一般 Galois 群逻辑为纸笔推论，并未作为已通过本项目 Lean 的整条定理链。

## PartitionDesign2.md

- L16　这里的行列式引用外部定理，尚未在此项目重跑平面 Ising 定理的证明。

## PastRadius18.md

- L14　整条无限体定理尚未端到端形式化。

## PerronDegree14.md

- L9　此段及从有限域证书到不可约性的标准代数论证为纸面推导；Lean 已验证的是矩阵 Frobenius 等式、秩、素数性和逆证书，尚未将 mathlib 的 Irreducible 或 GaloisGroup 与本例作端到端对接。

## PolygonGas4.md

- L24　物理偶图嵌入、循环计数的格点对称性、冲突森林界、随机排列和 Jensen、热力学极限在此是纸面推导。

## PortObstruction.md

- L10　必要性的树锁定、一般高阶导数与有限 M 连续性在此为纸面证明。

## Ports35.md

- L10　所得块含主根与互反根的和；更大的宽度尚未有不可约性证明。
- L29　维数的二项计数、Fourier 正交基的张成、镜像投影计数和 Perron/棋盘谱论桥接为书面推导。
- L29　Ports35.py 在 q=1/2、素数65521上从原始自旋作纵传、从2d_W+2个一维配分函数值用 Berlekamp–Massey 求阶；这是独立整数算法复核，附表后三个新旧比较中七列的数值证书尚未移入 Lean。

## Priority22.md

- L37　程序另给每个隐连通分量的位移秩 | 从尚未试过的有限隐分量与混合秩类选实际 Ising 消元。
- L41　数值与格点列表由程序复算，热力学极限是书面证明，不能称为端到端 Lean 认证。

## RadiusCheck19.md

- L15　这里明确使用外部输入。
- L22　这是引用手稿定理的推论，尚未独立形式化该手稿或重证其有线单臂估计。
- L29　临界单臂定理、局部有序耦合、GKS、热力学极限及 Lebowitz 不等式为文中列明的纸面或外部输入。

## RESEARCH-STATE.md

- L15　从 connected-seam.md 恢复局部连通项、逐点比值压力区间，以及普适临界 o(1/L) 路线的外部假设。
- L17　独立临界幂界仍缺少平均首次冲突概率的一致幂次上界。
- L17　尚未形式化整篇手稿。
- L27　全格组合与极限为纸面，谱界为整数核验。
- L29　三端口表示已经 Lean 核验；必要性的极限与高阶推广目前纸面。
- L33　任意整数层的配对覆盖、近邻与螺旋协变通过 Lean；从少数方向的两根键识别缺陷中心为纸面论证。
- L41　Lean 检查的是活动度非负、删冲突候选与加入环的有限权重不等式；环计数由独立程序验证，冲突界、随机排序及取体极限为纸面。
- L43　全格延拓及取极限仍为纸面。
- L45　采用这个阈值的极限步骤属纸面；有限的四状态不等式与取对数已由 OctaTilt.lean 核验。
- L49　局部多项式系数正性为 Lean 有限枚举，周期格秩及取极限属纸面。
- L53　Park 的三 Hamilton 环分解可把 Ising 配分函数写为三个环链配分函数乘以三份自旋处处相等的概率；TurnFootprints.three_cycle_glue 核验粘合有限和，Park 的外部 Lean 工程未在本轮重跑。
- L75　该几何计数与热力学极限在此作纸面推导；局部代数证明及八面体棱上邻居关系见 Lean。
- L79　纸面引用 https://math.caltech.edu/SimonPapers/65.pdf 和 https://arxiv.org/html/2611.31872v1 ，临界点上界本身未在此形式化。
- L99　验证深度审计见 PartitionAudit21.md，初筛原表 partition-trials.md；尚未深查的分割保持开放。
- L103　所有尚未排除的路线都保留在册。
- L107　Priority22 remains open.
- L125　Joined28.mixed_pressure_limit derives the conditional 5/3 mixed pressure error, from actual normalized finite Gibbs derivative, cap correlation envelopes, side-wall comparisons, counts, area accounting and a coarse surface bound, including limiting finite-window certificates.
- L126　Global numerical bracket unchanged; conditional critical extrapolation still lacks physical cap/mirror/correlation instantiation.
- L130　Projection to center and arms on the free 3×3 trajectory, uniform and one-layer conditional corner lifts and a sixth corner-arm observable have certified nonzero errors.

## Resume28.md

- L3　Round 27 independently reviewed a written O(R^(-5/3)) critical extrapolation; complete model-to-limit Lean proof remains open.
- L5　Distinguish checked files, pending assumptions and unconditional mathematical conclusions.
- L9　Additional RG28Coordinates and OctaBins28 are in progress, and the result is still conditional on geometric and probability inputs.

## Resume29.md

- L2　优先推进临界5/3书面证明的物理实例化，并测2×2主坐标到2×3真管的反馈。
- L4　中途核验：MixedVolume29.lean 已从偏移整数格纤维证明混合块每格点计数 2R³；MixedEdges29.lean 验证有限群切层重计的扣除多项式，真实形状到模层的对应另有书面证明，MixedEdges29.py 已独立枚举 R≤10。

## Resume30.md

- L3　Trial30.md 给出文献树及任意臂长十字项 −2t^(4L+4) 的书面证明，3×3 三个完整隐层由 Lean 核验，深度1…9独立复算。

## Resume32.md

- L3　所有结构仍服务于三维Ising解析解，该问题尚未解决。

## Resume33.md

- L3　终档：Width33.lean 给出端口朝向反例及20维负棋盘宇称块模证书；Width33.md 的 S20 群与根式障碍用了书面群论。
- L3　Center33 自由二层出发各规则仍缺角信息。

## Resume35.md

- L5　三点及以上厚度单列标记退化的条件性障碍见 Ports35Count.lean。

## Resume36.md

- L5　几何谱投影到截断图表的解析论证属书面证明。

## Return34.md

- L31　矩阵多项式的整除论证为这里的书面接合。
- L67　齐次字符求和、四阶稳定子群和独立向量数的完成为上述书面组合证明。

## Review27.md

- L3　下述几何与同步插键条件成立时，未发现推翻书面 O(R^(−5/3)) 外推的反例。
- L9　** 这是一项书面审查，未形式化外部概率定理及所有图形夹逼。

## RG28Square.md

- L44　它尚未检验非线性坐标能否在整条 Perron 轨道上吸收该项，也未给出随截面增长的临界压力误差幂次。

## RGTree24.md

- L3　本表为文献核查与研究建议，未对所引论文作 Lean 形式化。

## RGTree27.md

- L35　这条正规形路线尚未给出无限三维体压力的解析式。

## ribbon-pressure.md

- L29　三层计数和逐边对数估计已由 RibbonRecursion.lean 检查；几何坐标对应及热力学极限在此为纸面论证。

## RowCuts24.md

- L17　一般有限图的物理对应沿用 OctaTwist23.md 的书面证明。
- L21　凸性最优性为书面论证。

## ScrewClassification.md

- L11　此变体为纸面构造。

## SeamMoments29.md

- L8　SeamMoments29.lean 检查奇偶投影、谱矩方差和上界代数；谱表示与 Gibbs 平铺为以上书面步骤。

## SeamTube26.md

- L13　对其每一次接键，配分函数比为 cosh K (1+tanh K〈σ_iσ_j〉)，因大图的过去包含小图，GKS 保证大图增益至少一样大；若小图缺少对应邻柱则其增益按0计。
- L17　GKS、热力学极限、浮点区间执行属于书面论证与独立程序，未宣称为端到端 Lean 数值定理。

## sixth-order-and-winding.md

- L25　## 临界点的具体幂次及前提

## SquareParity.md

- L33　周期格秩及热力学极限的论证未在此文件形式化。

## Surface19.md

- L19　故尚未打开的正交切缝不会删去旧图已有的边。

## Tensor25.md

- L31　任意宽为2的方格带的面表示由上一节书面证明。

## TiltedTube8.md

- L17　两个非对称传递算子的有限谱证书用 TiltedTube8.py 的任意精度整数验证，物理覆盖极限为纸面推导。

## Trial30.md

- L39　任意宽与任意 L 的连通支撑唯一性和有限宽无限深解析极限为上述书面论证。
- L39　测试点区间为整数及区间算法证书，未在 Lean 中重做512维的特征向量数值包围。

## TripleRibbon13b.md

- L14　真实三维体压力尚未求出。

## Tube27.md

- L26　图形 GKS 与极限论证、实际浮点执行仍分别属于书面及程序证据。

## TubeGain25.md

- L15　热力学铺排、Jensen 步骤及上述模型对应是书面证明。

## Width33.md

- L46　Dedekind 的应用、幂级数提升、有限群与不可根式论证、一般 q 的负宇称谱对应为本篇书面证明。

## Width37.md

- L29　解析谱投影到有序算子、空段分解的物理拼接为书面论证。
- L45　Hankel37.lean 在 x=1、起宽6处核验 5×5 行列式的首个非零项为 131072 ε⁵；25个四阶余子式在零、一次阶均消失，故未知的 ε⁴、ε⁵ 系数无法改变该首项。

## winding-and-pei-audit.md

- L27　自适应探索的 Hoeffding 应用、Simon–Lieb 截割、FK 空间 Markov 性与红外界仍有外部输入。
- L29　故在外部 switching 恒等式的前提下也可用 D_e≤β⁻¹γ_L(x)。
- L39　从这些外部输入得到 |p_L(Kc)−p∞(Kc)|=O(L^(−1−1/23000))。
- L39　这是依赖手稿早期估计的推论；独立绕圈路线尚未达到这个指数，整篇手稿也未被端到端形式化。

## WiredEndpoints18.md

- L17　For each subsequent boundary site, given *all* the other spins, the conditional mean is tanh(K Σ neighbour spins) ≤ tanh(5K) since its degree is at most five.
- L17　The same upper bound holds after averaging over still-unrevealed spins, conditional on the already revealed ones.
- L23　WiredEndpoints18.lean checks surfaceBudget (sum of domain comparisons), pin_budget (product of conditional probabilities), cube_ratio, and undoLog.
- L23　GKS, the spin conditionals, the boundary pin limit and the physical partition-function arguments above are paper proofs.
