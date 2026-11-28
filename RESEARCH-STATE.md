# 三维 Ising 研究恢复记录

**原始问题**：我想让你帮我找一下三维 Ising 模型的解析解，如果没有也请给出一个证明，要求通过 Lean 语言的验证，尽可能地进行尝试，有什么结果或者需要查的都可以随时反馈。

**交接约定**：上下文接近上限或即将交接时，先更新本记录与最新推导，运行本目录的 checkpoint.py，确认生成的 ZIP 经逐文件 SHA-256 回读核验。若发生无预警的上下文切换，恢复时先核对本目录及最新归档，再继续两条路线。备份位置为项目下的 checkpoints，属于本机归档。

## 研究对象与证明口径

对象是零外场、均匀最近邻铁磁耦合 J>0 的三维简单立方格。K=J/(k_BT)，p(K)=lim log Z/|Λ|，物理自由能为 −k_BT p。目标为任意有限正温度、无限格点的精确自由能。尚无本项目取得的全温解析闭式或其不存在性证明。若要证明一般的“不存在解析解”，须先指定可容许的表达式类别。临界非解析性、有限截面高次数、特定候选失败均不排除其他形式的表达式。

## 迄今结果与恢复顺序

1. Ising.lean、Lattice.lean、Decimation.lean 定义有限模型并研究消元。SizeFlow.lean、PerronSeam.lean 等讨论轴向截面、拼缝和极限。按 h=x+y+z 斜分层时，有限周期柱与轴向周期柱的谱可以不同。
2. 从 tilted-recursion.md 恢复二维蜂窝/三角格精确局部权重、正试探向量及小截面核拼接。4×2 在一个有理温度点得到 14 次证书，不能外推为任意 L 的固定阶递推。
3. 从 connected-seam.md 恢复局部连通项、逐点比值压力区间，以及普适临界 o(1/L) 路线的外部假设。三角格能量相同的配置可产生不同局部场排列。4×3 中局部量相同的反例在方形截面上被精确对称性抵消。
4. 从 sixth-order-and-winding.md 恢复六阶 256 的图分解与双覆盖。周期柱倍增的差由奇绕障碍边集产生，最短长度 2L。低阶相消无法单独控制临界点的长圈。
5. **最新检查点（2026-11-26，香港）**：见 winding-and-pei-audit.md。路线一实现全阶奇偶边集递推、无重复归因的首次冲突递推、首两层计数与有限算例，发现压力差的展开有负系数。独立临界幂界仍缺少平均首次冲突概率的一致幂次上界。路线二核查 Pei 手稿 §§3–8 的有限修改、随机流路径及权重、局部事件比较、尺度优化。在接受所列外部概率估计时获得具体 O(L^(−1−1/23000)) 压力误差。尚未形式化整篇手稿。

## 可重复检查

### 第十一轮非周期试验，形状分类与高阶项逆向设计

逆向专岗已逐一检查单立方70种目标四角。精确消其余四角时，10种的log四体项恒为零，另60种在全部0<K<∞严格为负。若将部分其余角也先保留，基于“隐分量不能同时触及四臂”的最小新增端口数分别为 0/1/2 个，目标数为10/54/6。另一方面只有6张方形面的相关函数Pfaffian配对恒精确，这与log四体恒零不同。见 InverseCancellation.lean 及配套文档。WordRibbon12b.lean 核验指定双链模块共同二维通道；PartitionDesign13.md 与 TripleRibbon13b.lean 给三链反例，同K下 AABB 与 ABAB 的子压力排序在加入第三条链后翻转。模1009秩证书排除了取定有理 t 时低于16阶的常系数周期迹递推，未排除主根另有简化。所有结论均需保留分割对象、温度、边界和物理模型，不把子和排序当全格排序。

主目标保持均匀零场简单立方格三维体自由能。VisibleDiamonds11.lean/md 核验任意相继二步均选择不同正坐标轴的转向词，隐方格始终可求和，而残余半格中的完整单位面恰在相邻轴对所张坐标面相同时存在。若此频率为 f，边不交方环子和给 p≥log2+3log cosh K+[(1+f)/6]log(1+t⁴)。在 K=.221654626，纯平移常数词、机械无理转向词、三轴螺旋词的这个特定下界分别约 .767000971、.766713237、.766624322，它们刻画几何差异，未提高总下界。AperiodicDiamonds11 有独立几何/消元检验。WordRibbon12b 对两种指定的等长块及任意模块词的双链投影发现共同二维通道；Fibonacci 词的迹与行列式可递推，统一测试点的子压力贡献约 .000888211758。全体三维体压力与词无关。

分类专岗的 LatticeShapeSurvey.md 核对点动物、键动物、简单多边形及铺砌。在 2³ 格点上同一支撑有9种跨满偶边图，其中6种连通，ShapeSupport.lean 已验证。新十边连通物种（一方环与一六环只共一格点）每点有576种嵌入，Python 独立计数及 Lean native_decide 均确认。ShapeGain11.md/py 给出冲突界、全 K 正增量及区间计算：在精确 K=.221654626，纯本地计数至18边得到 p>0.77682268884；结合 Clisby–Liang–Slade 作者发布的20–32边环数得到 p>0.77694646830。HexTube9 的独立19点管证书给 p<0.77961851155，故同点区间宽<0.002672044。两界的改善来自连通形状及横截面，并非来自非周期单链的收缩。全格组合与极限为纸面，谱界为整数核验。

逆向专岗另行研究四点有效 log 权消失与四点相关可由 Pfaffian 重建。主线补充 PortObstruction.md/lean：若无隐分量同时触及目标端口，则指定高阶 log 项严格消失；若要求对所有独立可调耦合保证这一点，树锁定极限给必要性。三端口表示已经 Lean 核验；必要性的极限与高阶推广目前纸面。

### 分类、非平移对称与独立试验

本轮用户强调分割可以有旋转平移，亦可不具三维平移周期。综述岗完成 PartitionClassification.md；母格的带符号置换/平移群与具体分割的稳定子要分开，区分满秩、次周期、无周期，还需登记共享端口与精确收缩代价。ScrewClassification.md 和 ScrewMatching.lean 给出真正四重螺旋的最近邻二聚体匹配，纯平移仅为 (0,0,4j)。任意整数层的配对覆盖、近邻与螺旋协变通过 Lean；从少数方向的两根键识别缺陷中心为纸面论证。CutCatalogue.lean 和 SectionCatalogue.py 只针对线性无跳层、层内取纯平移商的受限子类。16 点时 (100),(110),(111) 经点群合并有 12、20、9 类，最大最短绕长 5、8、8。轨道数为整数程序核验，三个最大值由 Lean native_decide 检查。

设计岗及独立验证岗测试了真滑移 Klein 截面。16点、最短绕长8的 (111) 纯平移管与滑移管甚至全温首项诊断之外也可数值区分。在精确测试 K=0.221654626，前者给体压力上界约 0.780140530513，滑移管自身压力约 0.78018113。配合前轮全格下界 p>0.77672943，夹宽小于 0.00341111。管压不等于体压。见 TiltedTube8、PartitionDesign10、GlideTube10；几何经 Lean，16点谱值来自整数比较。第九轮 (111) 19点候选不作为本节数值结果。原问题仍是三维零场均匀最近邻简单立方 Ising 无限体积自由能，没有获得解析闭式或闭式不存在的证明。

### 共享接口、全尺寸递推与分割接力

第五轮见 PartitionDesign5.md、ContactGas5.md/py。只共一个顶点的双方面应作为有七个顶点、八条边的单一连通分量；只计一种配对会少算。主线将全权双面动物与所有长度≤18 的简单环合并，PolygonAudit.py 使用交图分量上界 13j nⱼ/3+2·1_{j=4} 估计单动物与简单环的冲突，同动物顺序随机并保守使用 735 个先行冲突。测试 K=0.221654626 的有向舍入区间给该显式下界 0.77672943003976568…，故 p>0.77672943。此为下界数值的围限，不是对 p 的双向围限。研究员和设计岗完成多个实际派单－验证回传；持续设计的过程不代替任何无限体积证明。

第四轮见 PartitionDesign4.md、PolygonGas4.md、EvenComponents.md。用互不共点的简单环建立硬核分区下界；长度≤18 时，PolygonAudit.py 固定字典序最小格点、去反向后得到每格长度 16、18 的简单环分别为 6840774 和 108088232。用有向舍入区间计算 K=0.221654626 处显式下界为 0.776616430567423…，从而 p>0.77661643。Lean 检查的是活动度非负、删冲突候选与加入环的有限权重不等式；环计数由独立程序验证，冲突界、随机排序及取体极限为纸面。把所有长度的简单环都纳入也在第八阶漏掉每点 30 个顶点相接的双方面。改用所有非空连通偶边集作为聚合物则有限盒上与原模型完全相等；阈值 m 为分量最多使用的键数，3ℓ²(ℓ−1)≤m 给 0≤p−p_m≤3log(1+t)/ℓ，包括 K_c。不等式不要求通常 log Z 的簇展开收敛，但计算 p_m 仍是有排斥的三维问题。设计岗的第五轮共享点/八边连通动物已转交接手人。

第三轮因仅留共面端口在测试点不够强，设计岗改用错位八点砖上的四个混合侧面。PartitionDesign3.md、BrickBasis3.md/lean 已由独立接手人验证。砖内四面只有一个全选冗余扇区，八个陪集代表长度为 0,4,4,4,4,6,6,8；B(c)=1+4c⁴+2c⁶+c⁸ 严格大于 (1+c⁴)³。全格商空间延拓给出 p≥log 2+3 log cosh K+¼log H₀+⅛log B(c)+⅜log(1+c⁴)。测试点 0.221654626 的下界为 0.77306177817046，较此前 0.7725964138591 提升 0.00046536431136。全格延拓及取极限仍为纸面。PairSources.lean 现已从实际六层周期的键掩码独立核验 3t⁴、t⁸，使用 native_decide。所有新结果均保留原模型，当前没有闭式或不存在证明。

第二轮设计/接手成果见 PartitionDesign2.md 与 PlanarCubes 系列。将双立方中心按 x 平面对配，可选择每立方四个共面端口，精确消去该面的四源配对缺陷；换为穿心四端口便出现 4t⁶(1−t²)⁶ 的缺陷。临界附近测试点，整个二维投影构造的每格压力上界约为 0.771089，低于立方面基的严格下界；这是对投影构造的上界，不是原三维体压力上界。独立两种比较的代码见 PlanarCubes.py。赤道截断障碍见 OctaObstruction.md 与 octa-tilt.md。后者通过逐对倾斜加强为凡 limsup d/|赤道|<k/(1+k)，源阶≤d 的直接截断损失仍为面积量级，k=tanh²(K/2)。采用这个阈值的极限步骤属纸面；有限的四状态不等式与取对数已由 OctaTilt.lean 核验。专岗的第二轮构造已交给偏好平面方法的 pfaffian_trial，并已建立双方直接发送验算报告的交接。

本轮总表见 partition-trials.md。FaceProjection.md/lean 核对坐标面辅助符号，PairGeometry.md/py 精确计数真实两条方格链。相邻链每六层有五个共享顶点，其中三个同接第三链，还有两条可见键。孤立周期簇上精确均匀拼接只剩相同偶源，二位和四位匹配的首项 3t⁴、t⁸。全格需各链源的异或等于可见边子集的边界。RibbonTransfer.py、RibbonRecursion.lean、ribbon-pressure.md 给无源双链开带任意长度的 8×8 周期传递，以及向任意宽斜棱柱推广的体压力夹界；修正后的 p_W 与 p 相差至多 [(8W−2)/(3W²)]log(1+t)。纵向递推的固定矩阵维数只属于双链，W×W 全截面的掩码状态数随面积增长。

专职 partition_designer 找到两套错位单位立方覆盖，带来的二方接口已由 tree_trial、cube_basis 分别接手。CubeBasis.md/lean 给出当前双立方下界：p≥log2+3log cosh K+(1/4)log H₀+(3/4)log(1+c⁴)，H₀=1+6t⁴+16t⁶+9t⁸，c=t+(1−t²)H₀′/(12H₀)。测试 K=0.221654626 时下界为 0.7725964139。局部多项式系数正性为 Lean 有限枚举，周期格秩及取极限属纸面。SquareParity.md/lean 的单位面基下界在同点为 0.7713131545。各方法下界只取最大，不能把所计入的相同回路重复相加。八面体固定源阶的赤道截断出现面积级误差，说明应先重求和可铺满界面的独立对再估计余项。设计 Agent 已按照用户要求在整批结题后重启第二轮分割研究。

### 直链与三向转弯；相连方格构成的一维分量

同期文献大汇总见 partition-literature.md，附原始论文与精确/近似适用范围。Park 的三 Hamilton 环分解可把 Ising 配分函数写为三个环链配分函数乘以三份自旋处处相等的概率；TurnFootprints.three_cycle_glue 核验粘合有限和，Park 的外部 Lean 工程未在本轮重跑。受其混合四阶环启发，另构造周期 2 的单位方环边分割：xy 面基点取 x,y 偶；xz 面基点取 x 奇、z 偶；yz 面基点取 y,z 奇。face_cover 检查 ℤ³ 的每条正向键恰在一个所选面，square_choices 检查独立翻转的权重。偶边长 ≥4 周期盒中每个面用了 4 条键，共 3V/4 面；任意所选面的并都是不同的偶子图。仅保留这些项，铁磁高温正展开直接给体压力下界 log 2 + 3 log cosh K + (3/4)log(1+t⁴)。在商空间中每个偶图陪集由各面取补配对，可按面把 t^k 和 t^(4−k) 加起来，未计入的陪集为剩余三维信息。该下界仅作可重复的基准，未论证优于其他现有界。

目标仍为零场、均匀耦合的三维简单立方 Ising 体自由能。步序 x,y,z 循环，n=x+y+z，链标签 key(p)=p−(⌊(n+2)/3⌋,⌊(n+1)/3⌋,⌊n/3⌋)。取标签横坐标加两倍第二坐标模 3 为零的隐链。对 p=(0,0,1) 层内的 ±x、±y 四臂，正负 x 两臂所接触的隐链集合不交。每条链的对数权重都缺至少一臂，故混合四阶差分为零，对任意 K、任意其他可见自旋及开边界成立；有限区域删键不会引入共同的隐链。该见证在 n≡1、x+2y≡0 (mod 3) 的中心重复。对直 z 链同选四臂，只有中心柱接触全部四臂；在上下对称盒中取下侧旁观自旋全正、上侧全负，两个输入场相消，留下精确星形 γ₄=log[1−(2t/(1+t²))⁴]/8<0（0<t=tanh K<1）。3×3×3 开盒在 exp(K)=5/4 枚举验证 −0.00390734643645 与零。直链非零公式使用上述对称条件，转弯后的零不依赖该条件。此结果说明四体支持可迁移，不能推出全局四体范数降低。

更强分割：选全部第 0 色，并选偶数层的第 1 色，条件于其余格点。给每个奇数层的第 0 色点 p，以所选两个连续步 eᵢ,eⱼ 画单位方格；两角 p+eᵢ、p+eⱼ 分属 0、1 色，同一终点 p+eᵢ+eⱼ 为 0 色。每个偶层第 1 色点如此出现一次（固定一层是平移双射）；它在两个方向各只有一个第 0 色邻居，故无法把两条链连在一起。偶层选点之间以及奇层选点之间均无键。所得无限分量为单位方格逐角首尾连接的链，自由截取只会删除节点或边。周期单元中选中自旋比例 1/2；开盒不必恰为一半。两条长度为 2 的并联支路均可精确求和。a=exp(2K)，g=exp(2h)，单支路 ++、--、+−（或−+）的正规化权重为 ga+1/a、g/a+a、g+1。其交叉比在 [1,cosh²(2K)]；并联时交叉比相乘，故 0≤J_eff≤log cosh(2K)。任何正二乘二核可用常数、两端的场和 J_eff 表示。将端点场并入链上局部场，由 StaircaseChains.contract 得每两个斜层一更新的相对展宽收缩率至多 ρ=2t²/(1+t⁴)<1。各次 J_eff 可不同，场可依赖全部固定的相邻自旋。故剩余计算能用一维消息，给三维残余半数自旋引入的多体权重仍须共同求和。此项不等于三维关联长度或临界截面误差。

TurnFootprints.lean 包含 key_forward、opposite_arms/disjoint_arms、missing_arm、star_ratio、star_sign、diamond、diamond_cap、contraction_parameter；几何到配分函数的组合解释如上。turn_quartet_check.py 独立精确枚举相同小盒四臂及一个外部构型下的半密度消元，27 点开盒实际消去 13 点。后续比较同一个自由能量时须共同对剩余构型求和。

### 可任意转弯的三色阶梯链

对角层 n=x+y+z。给每个层间隙任意指定一个正向轴，标签 z=0,x=1,y=2，令 b(n+1)−b(n) 等于该标签。顶点颜色为 (x+2y−b(n)) mod 3。每个点恰有一个同色前邻与一个同色后邻；沿链 n 严格递增。无限格上每层三色等密度。自由边界有限子图截出有限链段。无须假设三个方向在步序中等频。条件于另外两色，单色所有链段彼此独立；每点的场为 K 乘以剩余邻居的自旋和。取周期步序 z,x,y 得穿过三维空间的阶梯。用于周期盒须另行处理绕回的链，此处截断定理取自由边界。

记 a=exp(2K)、t=(a−1)/(a+1)=tanh K，链的初始消息为 1，遇场 h 后消息 R 更新为 (a gR+1)/(gR+a)，g=exp(2h)。链的对数配分函数用各点 G_h(R)=(exp(h)R+exp(−h))/(1+R) 相乘再取对数；长 N 链另乘 2(2cosh K)^(N−1)。关键是有序消息相对展宽 y/x−1 在同场更新后至多为此前的 t 倍。证明使用 (az+1)(z+a)−(a+1)²z=a(z−1)²。消息进入 [1/a,a]，在任意位置将其重置为 1 初始相对展宽至多 a−1，且任一正权观测 G 的两值比及逆比均不超过 y/x。每个 G 仅看最近 m 个前驱场，得到正的近似权重，再对另外两色共同求和即可定义 Z_m。自由边界任意有限体积 V 上每点压力的误差 ≤ (N_c/V) log(1+(a−1)t^m)，N_c 为消元色点数。证明对外场构型逐个成立，保证求和后依旧成立；这是整块压力的链记忆截断误差，不是有限盒相对无限体自由能的误差。固定有限 K 包括临界点均可用。剩余两色的一般求和尚无闭合，重复消色需重证。

StaircaseChains.lean 核验几何同色判据、消息上下界与单调、收缩、正权观测比、迭代和求和到 log Z 的比较；从物理配分函数到链递推的识别是上面的代数推导。staircase_check.py 用 exp(K)=5/4 在 3×2×2 开盒做独立有理数穷举，完整链与 4096 项自旋枚举完全相等。分割优先级：体消元与可控近似首选三色链；消特定阶绕圈首选四扭转平均；处理三邻外壳首选八面体；少数破坏平面性的键用平面扇区及 Pfaffian；六邻棋盘分割很快产生高体项。原目标是零场均匀三维简单立方 Ising 体自由能。现无解析闭式或其不存在的证明。

### 非矩形形状与斜面消元（2026-11-26）

模型仍为简单立方格最近邻、均匀耦合、零场 Ising，t=tanh K。取自由边界数字八面体 B_R={|x|+|y|+|z|≤R}；取其第一卦限则为格点四面体。八面体整张最外壳各点之间无边，每点的内邻居数等于非零坐标数。消去一个外点并除去常数后，1 个邻居给常数，2 个给 1+t²ab，3 个给 1+t²(ab+bc+ca)。三角形后者等价于两体等耦合 J₃=(1/4)log[(1+3t²)/(1−t²)] 和一个常数，棱边的 tanh J₂=t²。第一卦限四面体可同时消去 x+y+z=R 的整个斜面。

第二步取次外壳 p=(a,b,0)，a,b≥1，a+b=R−1。octa_ridge 直接检验全部近邻和四个外子点的父邻居。两条下层原始键的权重为 t，沿棱的两条诱导键权重为 w=t²。另外在 z=+1 和 z=−1 各有一对 J₃ 邻居，每对的两个自旋取相反值，可精确消去 p 所受的这部分场。四面体仅有 z=+1 的一对。固定这些邻居即可检验任何拟议的精确二体表示；其他未消元的二体边不影响四阶对数系数。

四个自由邻居的自旋乘积为正、负分别有 8 种配置，对相应权重取乘积 E、O。四阶对数系数为 log(E/O)/16。TetrahedralPeel.lean 中 local_table、parity_products、product_ratio、quartic_strict、quartic_log 给出 γ₄=(1/8)log[1−16t⁶/((1+t²)²(1+t⁴)²)]<0，对一切 0<t<1、R≥3 都成立。其高温首项是 −2t⁶；与其他六阶现象所测的量不同。钉住邻居是对有效权重作限制，并不声称钉住构型可替代热平均。结论排除这一消元顺序中精确的纯二体表示，尚不能排除四体以上重新求和后的闭合。八面体体积为 (4R³+6R²+8R+3)/3，跨边界的无向最近邻边数为 6(1+2R(R+1))；它是趋近同一体压力的 van Hove 序列。该几何计数与热力学极限在此作纸面推导；局部代数证明及八面体棱上邻居关系见 Lean。尚无由该展开推出的临界体压力误差幂次。

斜面内部也有同一类障碍。在 x,y,z>0 且 x+y+z=R−1 的位置，有三条原始内键与六条诱导横键。固定一个原始邻居为正，固定四个横邻居为两正两负，余下两条原始键与两条横键，用 w=tanh J₃。face_difference 与 face_strict 已通过 Lean：对 faceKernel 的 E−O 等于 −32t²w²(1−t²)^7(1+t²)(1−w²)^4[(1+w²)^2−4t²w²]，严格为负。八面体有 8 binom(R−2,2) 个这样的候选位置（R≥4）；逐点检测成立，其权重不可直接相加。斜平面二点几何信息仍可用作近似，纯二体对数权重已经不足以精确表达该更新。这里的条件四体项也可能接收未固定模型中的更高体项的贡献。下一步宜比较保留此四点几何后的邻近更新，检验跨三角形的关联余项。

2026-11-26 续算：目标仍是零场均匀简单立方格 Ising 模型的无限体积自由能。SectorFold.lean 已用现有 4.8.0 工具链独立检查。replica_square 将两个相同有限块的一一匹配均匀接缝展开为 Σ_S t^|S| m_S²，其中 t=tanh K、m_S 为未拼接块边界自旋乘积的均值；须从物理配分函数除去 Z_A² cosh(K)^n。sector_tail 和 log_tail 给出留到半数端点时每次拼接的对数误差 ≤ (2√t)^n，利用 |m_S|≤1 及空集贡献为 1。经典外部红外界 K_c≤W/6≈0.25273 小于 atanh(1/4)，故该截断界覆盖临界点的开邻域。纸面引用 https://math.caltech.edu/SimonPapers/65.pdf 和 https://arxiv.org/html/2611.31872v1 ，临界点上界本身未在此形式化。三维斜平面的多邻居拼接需要另行核对两个边界源是否匹配；此处仅对相同块的对应自旋拼接断言平方公式。尾界针对选中边的数目，高温展开的总次数、绕圈图总长和截面有限尺寸误差是其他量。

hamming_fold 对任意有限距离核精确分箱；即使每次拼接只需 n+1 个距离权重，单独这些权重仍不能决定下一层。row_obstruction 的三点算例在交换相邻对与端点对后保持距离直方图，用开放链作下一层后产生 c v² t(1−t) 的差。4×3×2 开板上，混合差分消除只依赖单键的贡献。设有两条可调内部竖键，归一化偶图配分函数为 a+bu+cv+duv，交叉行列式 ad−bc=t²(1−t²)^6 H(t²)，H 有 33 个严格正系数（slab_det 为 native_decide 枚举证书）。two_bridge_fold.py 独立复算；均匀 t=5/23 的混合对数压力每点为 0.000110482094761。与上回的四点配对缺陷是不同观测量。尚需控制低端点数的长程关联，或找到能在逐层更新时保持的几何分组。外部方法参考 mathlib 的 Algebra.Group.ForwardDiff 及 2026 年 FRI folding 形式化报告 https://arxiv.org/abs/2605.30106 ；本地物理命题均单独证明。

最新续算见 sector-elimination.md 和 BridgeSectors.lean。开边界 3×3×2 板通过删除中央竖键化为两个平面扇区，共面四点函数的配对缺陷是显式的正多项式（均匀情形从 4t¹⁰ 起）。另以周期和反周期接缝的压力平均消去所有总奇绕项；两方向四种接缝的平均与体压力的高温系数匹配至严格低于 4L 阶，L=3 精确算得 3,22,375/2,1980。两者均未给出独立的临界尾界或全温三维自由能。后续若压缩扇区，须检查不同扇区之间的交叉项。

下一步可直接从 WindingHazard.lean 的 survival_cost 入手。需要估计不同接缝边的平均首次冲突概率，且在发送柱高到无穷时保持一致；双端点 θ 图已有全温求和，超过两端点时需要跟踪边界奇偶扇区。Pei 路线待补的是随机流 switching、红外界、FK 条件化和探索集中性到论文中间不等式的形式化衔接。任何独立的绕圈估计都应先对照 L=2 的负十阶系数和 L=3 的 20/3、220。

工具链为 Lean 4.8.0、mathlib v4.8.0。项目 lakefile 只声明了部分库；新文件宜逐个执行 lake env lean 文件名。此机器也可调用临时目录下 IsingLean480/lean-4.8.0-windows/bin/lean.exe，并令 LEAN_PATH 包含 ising-mathlib4-v4.8.0/.lake/build/lib 及各依赖的 .lake/build/lib。本轮直接检查 WindingSeries.lean、WindingHazard.lean、PeiTwoArm.lean、PeiCurrents.lean 和 PeiScales.lean。有限图系数若使用 native_decide，其公理依赖含 Lean.ofReduceBool。归档含源码、配置、推导、复算脚本和图，依赖缓存由指定工具链重建。

第十六轮从三链追查字序翻转，并把不接触的块联合打包。入口 BundledBlocks16.md / .lean（条件因子化、任意块数、两翼独立近似的精确协方差余项），Trial16Inverse.md（16个投影比较），PartitionDesign16 和 WingPack16（构造与独立几何复核）。新增十二边双环在 ShapeSupport.lean 中计为 6672+2634 个；BundleGain16.py 同温给出 0.77700589481 < p < 0.77961851155。有限截面的正负字序均不能直接转作体自由能差；临界截面误差幂次和原三维模型闭式仍待解决。

第十七轮仅追踪主增长率。WingDegree17.lean 核验八态两翼条带 t=9/41 的整矩阵湮灭及有限域不可约性所需计算；群论和物理归一化见本轮说明。WingPerron17.* 独立核验单模块主根乘法失败及正向量界。Trial17Perron.* 用字对到四字标量证书控制任意周期序列；等字对频数的严格反例排除精确闭合。CausalPerron17.md/.lean/.py 基于正相关与插键恒等式，在真实三维体积极限得到含两个无限过去端点相关的精确表示；有限 4×5×6 过去的有理区间将 K=0.221654626 的体压力下界提高到 0.77711146987058。上界仍为 0.77961851155。临界截面误差幂次、两个端点相关的闭式以及原问题未解。

第十八轮专攻 c_x,c_y。CausalClosure18.md/.lean 给出精确三角二点抵消，并以同一 3×2 截面两个目标的全温反例排除通用二数补层。PastRadius18.md/.lean 以平铺开箱控制两个非负插键误差，得到各自自由过去误差 ≤6/(R+1)，体压力单侧误差 ≤[3log(1+t tanh²(5K))−S_R]/(R+1)。WiredEndpoints18.md/.lean/.py 给出可直接计算的固定正边界上界，证明自由/固定两端压力夹宽 ≤6log(1+tanh(5K))/(R+1)，并以有限精确枚举复核。幂次 1 在临界也有效，尚无更快幂次或闭式；全体模型最窄已报告数值夹界见第十七轮。大半径示例代入误差公式，未对该大邻域数值配分。

第十九轮（香港 2026-11-27）。CausalTriple19：三角内部键精确闭合，首根外键引入四点 Q；六二点 Pfaffian 在一个下层精确、两个下层失效，更新误差首项 2t¹¹。Surface19：有限自由立方 q_N 的 2q_{2N}−q_N 一侧消面，误差 o(1/N)，此结论不需临界幂输入。RadiusCheck19：对切面内部与边缘分开计，利用有序自旋耦合及 Pei v1 定理1.2 所报有线磁化上界，将该立方估计的误差推进至 O(N^{−1−1/100000})，临界在内；这是依赖外部手稿的命题。中心 p_R 是另一种量，R=1 的 3p_2−2p_1 超过严格体压力上界；其固定亚临界 K 时误差可指数控制，K_c 处本轮未证明中心量单独有更高幂。解析解仍开放。三份 .lean、两份 .py 及说明应一并恢复。

第二十轮（香港 2026-11-27）。CausalResidual20：固定 3×2 截面真实三层与双层修正之差为 6t¹³+82t¹⁵+O(t¹⁷)；任意 h≥2 的首项为 (4h−6)t^(2h+7)，有限整数表结合投影差分延拓。TubeAlgebra20.md 是全深度重建入口：任意 K 用矩形反射合并到14阶，主根伴随行给完整修正 E∞。TubeField20 在 t=9/41 认证 E∞ 自身的有理最低次数为14；TubeMemory20 用独立自旋轨道和实温收缩核对。Infrared20：切面增益按至缺陷面的实际距离平均，所有固定 K<Kc（或紧子区间统一）给全有限箱外推压力 O_K(N^-2)，不依赖 Pei；临界二维面计数恰耗尽红外两点积提供的两次幂，未得到临界无 Pei 的 1+δ。第十九轮无临界幂输入的 o(1/N) 及依赖 Pei 的临界推论仍需分开使用。完整无限三维晶格的解析解仍是目标。本轮四份 Lean 均实跑 exit 0。

第二十一轮（香港 2026-11-27）。验证深度审计见 PartitionAudit21.md，初筛原表 partition-trials.md；尚未深查的分割保持开放。CausalWidth21：3×3 相对3×2无限深修正在同温增加 1.33566379613e−8；跨宽精确读出必须保留指定奇源，固定深度 h=2,3 给任意宽度首项；无均匀二维截面尾估计，不以继续放大代替证明。Grouped21：原始切面协方差同号，恢复键后总响应的改变量在两个方格例子中符号相反；倍增标准化误差总和≤3K与自选尺度对数改善，全临界固定尺度1+δ仍未独立获得。StraightColumn21：重查旧直柱候选，交错消去半数柱可用有限纵向记忆 m，真三维每点压力的这部分误差≤K(tanh K)^m，横宽一致；剩余显柱系统仍需求解。未给三维解析解或其不存在性证明。

第22轮中途恢复点（香港 2026-11-27）。用户要求所有未被正式排除的候选按优先级扩大。不要把特定公式的反例升级为整类分割不可能。已有 PartitionScale22.py/.csv/.lean/.md，10种开箱分边在 2³、4³、8³、16³ 的缺失回路维数及指标；CausalBox22.py 以 5×13×4 有限过去将同温真体压力下界提高至 0.77737195136818；配对上界0.77961851155。FKPorts22、DomainWall22、Animals22、HotrgSpectrum22、CvmPrism22、ColumnBonds22、FaceStack22、LayerWitness22 与 PrimeShapes22 为本轮独立结果。HamiltonWindow22 正整理最后证书。待完成优先清单和最终统一备份。历史 21 轮概览在 PartitionAudit21.md；目标始终为三维最近邻零场模型的无限体自由能解析解。

第22轮完成记录（接上面的中途恢复点）。优先清单 Priority22.md、40组对照表 PartitionScale22.csv 及证明 PartitionScale22.md。独立分支已完整落盘：FKPorts22/HamiltonWindow22/TetraParam22，DomainWall22/Animals22/OctaBlocks22，HotrgSpectrum22/CvmPrism22/CommutingLayer22。主线另见 CausalBox22、PartitionScale22、ColumnBonds22、LayerWitness22、FaceStack22、DimerChain22、GlideFamily22、PrimeShapes22。八面体逐行保留全部偶源可将同一有限八面体内每点拼接损失降到 Θ_K(R^-2)，故重新提到第一优先；它不控制到体极限的几何误差。真三维压力在 K=0.221654626 现有 0.77737195136818 < p < 0.77961851155。所有尚未排除的路线都保留在册。四面体证书、两参数不交换及 BCC 三体差分只对所列族有效。校验过文件的完整快照在 checkpoints 内，含 Lean 源与恢复说明；构建缓存按既有工具链另建。

Round 23 in progress: preserve cubic zero-field Ising bulk pressure as target. Compare free octahedra R and 2R; rows-even projection via Fourier twists, exactly 2R independent adjacent-row sign changes. Each twist removes the common equator bonds crossing its row cuts, leaving signed upper-half bonds. Positive even-subgraph expansion bounds its relative weight by sech(K) to the number removed. This predicts row entropy 2R log 2 up to a size-independent constant for K>0. Geometry to infinite volume remains distinct. FK three-spine symmetric and anisotropic kernels under independent verification. Keep Priority22 queue. No critical bulk rate upgrade certified.

23 completed: OctaTwist23, OctaSurface23 and FKThree23 contain proof scopes and reproductions. Row correction leaves O_K(1/V), the mixed octa/tetra geometry yields a written o(1/R) two-scale argument for K≤Kc, no explicit enhanced bulk power or cubic closed form. Straight third comb closes in two states; 1,1,3 and 1,3,5 bypasses require 3 and 4 respectively for the full homogeneous scalar sequence. Priority22 remains open. Next target: bound face-insertion local sensitivity quantitatively, integrate energy along K when using pressure bounds.

Round 24: RowCuts24.md/.lean/.py compare free octahedron and cube with axial and diagonal equator labels. Octa diagonal u=x+y attains optimal bottleneck and Jensen minimum for deletion-bound among 2R nearest-label cuts; corrected finite pressure error ≤2R sech(K)^(2R)/V. Cube axis achieves analogous exponential bound. Bulk critical geometric remainder still open. RGTree24.md collects independent source-tree research. Prior queue retained.

Round 25 underway. OctaTilt25 adds certified algebra for strict inhomogeneous trial-octahedron improvement of the finite variational bulk upper bound; uniform physical K throughout. Octa25 quantitative seam certificate, FK25 nonstationary comb matching, Tensor25 shared-edge correction in progress with separate agents. Keep Priority22.

Round 25 results: corrected diagonal octahedral projection error e_R=2R sech(K)^(2R)/V plus explicit geometric modulus via finite plus magnetization, with large constants; Octa25.md lists bounds and proof scopes. FK25Moving has matching condition for a moving 2D subspace, arbitrary-axis words and uncompensated Hankel obstruction. Tensor25 gives exact one-bit correction per adjacent face in width-two column-bond slab, eight states after summing columns. TubeGain25 obtains positive full-volume packing increment log(1+B)/256 over the same independent-face lower bound, not over previous best; RingGate25 proves the first ring missed by all four local face gates in width three. OctaTilt25 compares variational trial blocks without changing physical uniform K. Next priority: quantify m+(r,Kc) or directly bound incremental bond-energy comparison, carry eight-edge perimeter information to wider partition. Keep Priority22 queue intact. No complete analytic solution / nonexistence theorem.

Round 26 interim: Tensor26 true 3×3×N 256-state signed loop transfer verified; FK26 common physical K symbols with detour, switch density; Octa26 full geometry squared-magnetisation modulus and single mirror algebraic bound. SeamTube26 proves p≥f(P+origin)−f(P) for any finite horizontal causal past and infinite-length cylinders. Numerical oriented boundary improves old critical-test lower at K=0.221654626. Final results will be added after all shape intervals finish. Other priority candidates retained.

Round 26 complete: at K*=0.221654626 the 23-column causal tube test gives p>0.77744357554037 (previous >0.77737195136818); saved scripts and outward enclosure in SeamTube26.md. With historical upper bound p<0.77961851155. Complete geometry critical exponent unresolved. All four new Lean files verified including Octa26, Tensor26, FK26Growth, SeamTube26. No exact infinite-volume solution or general nonexistence theorem.

Round 27 mid-checkpoint: three-agent queue incl dedicated literature task after FK27. New proof candidate mixed R^-5/3 via full-plane chamber dominance, three symmetric side-wall steps then cap interpolation Lebowitz+pointwise IR; independent audit requested. CriticalShell27 extends to unshifted octa for all integer radii using same profile for odd shells. Screw27 uses height quotients to improve bulk upper; Tube27 new lower at exact test K*. Waiting for independent audit and literature artifacts. Target still 3D bulk thermodynamic solution.

Round 27: independently reviewed written 0≤K≤Kc mixed two-scale pressure error O(R^-5/3), extending to original integer-radius free octahedron; Octa27.md, CriticalShell27.md, Review27.md explicitly list geometry, GKS/DSS/Lebowitz and infrared inputs, scope of Lean. No numerical prefactor or closed form. At decimal test K*, Tube27 lower >0.77749749466378 and Screw27 upper <0.77904369571431; new width <0.00154620105053. FK27Windows: uniform physical-edge K, optimal growth iff defect density vanishes at fixed switch density; fixed pattern frequencies insufficient, all window lengths have distinct equal-frequency periodic counterexamples. Independent RG literature deep dive RGTree27 with locally run Lean. Earlier three-dimensional target and Priority22 queue remain active.

RGTree27.md records three original literature branches, fixed-revision third-party source audit and local Lean proofs including finite-moment localization, nonresonance with feedback and connected subtraction on a square. Independent all-six-file local Lean run succeeded; numerical bounds independently certified by scripts. Final review in Review27.md.

Round 28 completed: all six new modules checked in one Verify28.ps1 run with Lean 4.8.0/mathlib 4.8.0. Joined28.mixed_pressure_limit derives the conditional 5/3 mixed pressure error, from actual normalized finite Gibbs derivative, cap correlation envelopes, side-wall comparisons, counts, area accounting and a coarse surface bound, including limiting finite-window certificates. OctaBins28 gives a concrete integer strip count. Joined28.md enumerates the outstanding physical instantiations. RG28Square shows pair-only feedback starts −8K^8 in the free 2×2 tube; RG28Coordinates proves the exact adjugate-coordinate update, with a mod-11 quartic obstruction. The pressure exponent is not a critical exponent or a closed form. No new numerical bulk interval claimed. Check Resume28.md after reset. The round-27 interval and Priority22 queue stand.
Round 29: Resume29.md, Geo29.md and PhysicalStrips29.lean give actual dyadic mixed-cell cuts, global bin/rim counts and a safe local window for every nonparallel listed wall. MixedAccounting29.md records the mixed volume and seam polynomial and its remaining Lean interface. RG29Seam.md and SeamMoments29.md give one- and two-step small-block spectral trials for the physical six-column tube. Global numerical bracket unchanged; conditional critical extrapolation still lacks physical cap/mirror/correlation instantiation. Backup includes all round-29 sources.
Round 30: user prioritizes an analytic solution of the standard uniform simple-cubic Ising model; intensive pressure is only one observable. Modes30 and Rank30 diagnose leakage at the second sewn layer for all finite K>0. Tube30 verifies the arbitrary-length 20-orbit recurrence and the 14-orbit free-boundary case; Hankel30 certifies a sharp generic order of 14 for the latter scalar sequence via a finite-field inverse. Trial30 and Visible30 investigate literature-motivated pair and visible-plaquette product coordinates and the connected cross term for arbitrary arm lengths. See Resume30.md for exact scopes.
Round 31: exact finite-bipartite-slice TJT pairing with physical K (Bipartite31), generic order 41 for free 2×4 (Width31 and Width31Hankel), all-width full row-to-row flattening rank of finite-depth 2×W positive boundaries plus the Perron fixed-point refinement (Reflect31); hidden-star common parameters reproduce all-arm leading terms, but the true infinite-depth 3×3 term differs at order ten; exact four-terminal wheel for one hidden layer fails with frozen weights on the next (Hidden31). Proof boundaries and next tests in Resume31.md.
Round 32: normalized leading reciprocal-pair sums have exact degrees 7 and 20 over Q(q) for 2×3 and 2×4, precluding a rational scalar update; folded column histories generate trace moments instead. In the four-terminal two-layer marginal, ring weight t²+3t⁴ cancels the gap residual only. Planar wheels of arbitrary weights violate the strictly positive avoided-crossing defect. Two diagonal couplings (equal by symmetry) plus updated rim and spokes exactly realize this two-layer marginal at all finite K>0, via explicit radicals. Complete four-arm data alone do not propagate on general legal initial boundaries. See Resume32.md, Pair32.md, Wheel32.md and Crossing32.md for scopes; no full 3D analytic solution.
Round 33: 2×3 marked-port kernels generate a 20-dimensional reciprocal-pair block at 2×4; S20 rules out radicals over the whole old spectrum (written group theory supported by checked modular certificates). Projection to center and arms on the free 3×3 trajectory, uniform and one-layer conditional corner lifts and a sixth corner-arm observable have certified nonzero errors. Return33 verifies the exact delayed update at every depth and positive return at all lags in the original Walsh transfer. Chains33 and Predict33 independently sum hidden one-dimensional chains along each arm history, with full polynomial agreement to the physical third layer. Backups and next priority in Resume33.md.

## 第34轮　对角返回与带朝向接缝
接续入口 Resume34.md。Return34.md、Width34.md、Bands34.md 分别记录了 3×3 的精确长返回核、由四列构造五列主配对和以及任意宽度真正可见的自由端高温谱带。重跑用 Verify34.ps1。有限截面的阶数与一般三维解析解的存在问题仍须区分。

## 第35轮　双行任意宽的首反馈与约化字
接续入口 Resume35.md。首反馈精确生成函数为 N/D²，所需新增信息是原三坐标的切向量；见 LocalFeedback35.md。五列十条消项来自空约化字扇区，任意双行宽适用，厚度三及以上同一单列标签退化；见 Ports35.md。全套核验 Verify35.ps1。

## 第36轮　走出纯 D³ 递推，检验三行双列与镜像构造
接续入口 Resume36.md。双行全谱带相对 t⁴ 系数的全宽母函数已证为 N/[D³(1−xz)]（含真空），新增显式传播 8x^W/(1+x)。Width1to10-36.csv 给出符号高温展开的所有系数至宽10。相邻双列的三行真传递保留全局奇偶，固定局域块的对易子仅标量；中央镜像配对给可预先消去的非主谱根。阅读 AllWidth36.md、Joint36.md，复验 Verify36.ps1。本轮未取得三维整温区解析解。

奇高 H、宽 W=8s 的镜像推广和对照主根的极限见 MainRoot36.md 与 Joint36Height.lean。谱支单点增长率极限为 q sqrt(1−q²)，新增可解谱因子与三维主谱保持分离。

## 第37轮　双行六阶和真实主根的自由端可见模式
接续入口 Resume37.md。六阶分母 D⁴(1−xz)³，老三坐标与交叉双坐标能在截断温度环推进相对 t⁶，充分小正温度参数 t 的真实加权谱带宽度序列至少五维；见 Width37.md。镜像正试探、平面改键及可转为主根下界的正漏项见 Mirror37.md、MirrorTrial37.md、PlanarTrial37.md。全项目复验脚本 Verify37.ps1。

## 第38轮　集体激发与真实主态
见 Resume38.md、Collective38.md。双激发首阶传播在任意截面环面可精确求和；真实主态对数中 T 形四体项的首项为 −2t⁷。

## 第39轮　四点集体激发、宽度规律与证明缺口
最新目标表述以用户指示为准，三维 Ising 解析解为主，体自由能是可选切入点。见 Resume39.md、Collective39.md 与 LeanAudit39.md。

## 第40轮　模拟启发的消项与窄类不存在证据
见 Simulation40.md、Resume40.md、Obstruction40.lean。

## 第41轮　六端点与真实管主态
见 SixPorts41.md、Resume41.md。以有限图GKS夹界控制任意纵深，求得六端口同序铁磁平面混合数的严格上下界。

## 第42轮　任意宽度单柱谱消元
见 Resume42.md、Pole42.md、Delay42.md；较小截面的奇谱传递精确地控制删除一柱的主根修正。

## 第43轮　原始集体激发的密度门槛
见 Cut43.md、Resume43.md；任意宽度的主态/主根截断界、真实临界邻域的有限盒证书，以及平面固定源数块的变分表示。

## 第44轮　固定阶谱增长与直线解析生成函数
见 Grade44.md、Resume44.md。第44轮备份含真实主态翻转首项、全长直线公式、连通形状至十阶与真实物理点的误差检验。
