# 主题、适用范围与重试条件

这些主题归纳已有路线，用于查重。新结果仍以原文中的变量、假设、量词和证明状态为准。按编号查找可用[逐轮索引](ROUNDS.md)。

## BASIC

**无场有限格和条件均值**　相关轮次 1-2,79,85,88,186

已有有限盒、逐键高温展开、奇偶源和局部条件更新。

改变边界、外场或要验证的极限时才另建模型。

[Ising.lean](../Ising.lean) · [Lattice.lean](../Lattice.lean) · [Decimation.lean](../Decimation.lean) · [Cubic85.py](../Cubic85.py) · [NoRange88.md](../NoRange88.md) · [Temperature186.md](../Temperature186.md)

## SLANT

**斜切面与三角格试探**　相关轮次 1-10,75-76,80-85,96-97

局部三角格映射已有。相同三角格能量不保证传递权相同，且某些小图的区别会被对称性抵消。

需要新的可辨局部项和另一个截面的检验。

[tilted-recursion.md](../tilted-recursion.md) · [connected-seam.md](../connected-seam.md) · [Resume80.md](../Resume80.md) · [Resume83.md](../Resume83.md) · [Resume96.md](../Resume96.md)

## WIND

**奇绕圈与扭转投影**　相关轮次 1-10,22-24,100,189,194

最短圈、首冲突和对数奇偶投影已知。第 189 轮区分有限平面与无限高，194 的目标是不同边长的温度关系。

先区分周期柱、立方盒、固定阶与临界长尾。

[sixth-order-and-winding.md](../sixth-order-and-winding.md) · [sector-elimination.md](../sector-elimination.md) · [winding-and-pei-audit.md](../winding-and-pei-audit.md) · [Winding189.md](../Winding189.md) · [Winding194.md](../Winding194.md)

## SHAPE

**形状、螺旋和非周期分割**　相关轮次 1-16,21-22

已有形状和空间群分类、非周期转向、共享接口试验。不同平移原胞不一定给出不同统计问题。

比较带方向的端口、关联方式、真实局域权，避免只换外形。

[PartitionClassification.md](../PartitionClassification.md) · [ScrewClassification.md](../ScrewClassification.md) · [LatticeShapeSurvey.md](../LatticeShapeSurvey.md) · [AperiodicDiamonds11.md](../AperiodicDiamonds11.md) · [PartitionAudit21.md](../PartitionAudit21.md) · [Priority22.md](../Priority22.md)

## BOUNDS

**管和分割的有限上下界**　相关轮次 3-11,17,22,25-27,150-152

已有八点砖、短环、斜管和接缝夹界。正温测试点与真临界点必须分开。

限在能推回模型方程或严格改善既有界的情况。

[BrickBasis3.md](../BrickBasis3.md) · [PolygonGas4.md](../PolygonGas4.md) · [HexTube9.md](../HexTube9.md) · [SeamTube26.md](../SeamTube26.md) · [Screw27.md](../Screw27.md) · [Resume152.md](../Resume152.md)

## SHARED

**两链、三链与分离块**　相关轮次 11-16,21-22

固定接口条件后的因子分解已有。共享外部变量时边缘化不能逐块独立，第三链会改变排序。

新增项需改变原先不可区分的接口状态。

[WordRibbon12b.md](../WordRibbon12b.md) · [TripleRibbon13b.md](../TripleRibbon13b.md) · [BundledBlocks16.md](../BundledBlocks16.md) · [Grouped21.md](../Grouped21.md)

## CAUSAL

**有限过去、端点与四点缺项**　相关轮次 17-22,79,180-185

相同二点输入能给出不同输出。补对角仍有四点缺项。

若候选没有含位置或对应的四点信息，引用原反例。

[CausalPerron17.md](../CausalPerron17.md) · [CausalClosure18.md](../CausalClosure18.md) · [CausalTriple19.md](../CausalTriple19.md) · [CausalResidual20.md](../CausalResidual20.md) · [CausalWidth21.md](../CausalWidth21.md) · [Resume183.md](../Resume183.md)

## OCTA

**临界外推与八面体**　相关轮次 19-20,22-29

几何归账、协方差求和和条件误差已有分段验证。未形式化的概率输入不能据此删掉。

只补尚缺的格边归类、概率定理或独立更强界。

[Surface19.md](../Surface19.md) · [Infrared20.md](../Infrared20.md) · [Octa25.md](../Octa25.md) · [Octa26.md](../Octa26.md) · [CriticalShell27.md](../CriticalShell27.md) · [Joined28.md](../Joined28.md) · [Geo29.md](../Geo29.md)

## FK

**FK 梳与修正张量**　相关轮次 22-27

端口增长、三梳和小管修正已有。一般传递秩与标量主增长率分开判定。

需要约束真实初、末态或证明约化后仍可见。

[FKPorts22.md](../FKPorts22.md) · [FKThree23.md](../FKThree23.md) · [Tensor25.md](../Tensor25.md) · [Tensor26.md](../Tensor26.md) · [FK26Growth.md](../FK26Growth.md) · [FK27Windows.md](../FK27Windows.md)

## RG

**重整化、正规形和粗格**　相关轮次 24,27-29,169-179

正规形和反馈已有文献链和小截面检验。缩半后实际仍共享约束。

给出原坐标不能表示的项和新坐标对它的作用。

[RGTree24.md](../RGTree24.md) · [RGTree27.md](../RGTree27.md) · [RG28Coordinates.md](../RG28Coordinates.md) · [RG29Seam.md](../RG29Seam.md) · [Coarse169.md](../Coarse169.md)

## WIDTH

**有限管主根与配对和**　相关轮次 14,17,20,30-37,54,77-78,97,115,158

小截面的四次式有更大截面的次数反例。模素数证据和有理特化必须保留温度、对称扇区与端权条件。

只讨论不同表示类、全宽证明或与主根相关的新不变量。

[PerronDegree14.md](../PerronDegree14.md) · [Resume33.md](../Resume33.md) · [Resume77.md](../Resume77.md) · [Resume78.md](../Resume78.md) · [Resume97.md](../Resume97.md) · [Resume158.md](../Resume158.md)

## WHEEL

**辅助自旋、轮图和十字臂**　相关轮次 30-34,38,52-55,126

已有四模式传递、轮权、角臂返回以及孤立星管的精确式。接合后次数与反馈均能变化。

先检验接合处或改变量的首个残量。

[Resume30.md](../Resume30.md) · [Resume32.md](../Resume32.md) · [Resume34.md](../Resume34.md) · [Resume53.md](../Resume53.md) · [Resume54.md](../Resume54.md) · [StarPair126.md](../StarPair126.md)

## BAND

**双行谱带与有限宽反馈**　相关轮次 31-39,42-44,60,114-118

双行反馈已到相对六阶，有全宽母函数。一般态的守恒量不能直接当成自由端主模。

新增阶必须指出能判别的独立模式，旧宽度不重复扫。

[Resume34.md](../Resume34.md) · [AllWidth36.md](../AllWidth36.md) · [Jet37.md](../Jet37.md) · [Mirror37.md](../Mirror37.md) · [Resume60.md](../Resume60.md) · [Resume114.md](../Resume114.md)

## COLLECT

**集体激发与动量色散**　相关轮次 38-44,85-91,123-124,136-148

已有二粒子低阶传播、八阶同能量分裂及高极点到移动谱支。最低谱壳不等于完整相关。

新试探须说明对额外谐波或非主谱带的预测。

[Collective38.md](../Collective38.md) · [Collective39.md](../Collective39.md) · [Resume87.md](../Resume87.md) · [Resume88.md](../Resume88.md) · [Resume124.md](../Resume124.md)

## LOW

**低温直串、树和闭环**　相关轮次 44-51,61-62,130-132

直线、树、圈与最近邻低温收敛展开已有。子族的有理性或代数限制不能替代总体。

检查是否多覆盖了一种未处理支撑或给出了尾项控制。

[Grade44.md](../Grade44.md) · [Resume45.md](../Resume45.md) · [Resume61.md](../Resume61.md) · [Resume130.md](../Resume130.md) · [Resume131.md](../Resume131.md) · [Resume132.md](../Resume132.md)

## DECIMATE

**棋盘消元与粗粒化**　相关轮次 56-59,63-64,126-129,160-170

棋盘与指数七消元会再生多体项，拼接恒等式有适用条件。正双副本并非两个独立副本。

只有改变闭合变量或精确处理已知交互才值得重做。

[Resume56.md](../Resume56.md) · [Resume59.md](../Resume59.md) · [Resume64.md](../Resume64.md) · [Resume127.md](../Resume127.md) · [Resume128.md](../Resume128.md) · [Resume129.md](../Resume129.md) · [Resume169.md](../Resume169.md)

## SLAB

**平面展开、面间返回与薄板**　相关轮次 65-74,95,99,111,117-124,134,189

低维平面相关、薄板增量和有限超额阶已重排。独立纵向变量展开和统一温度展开要分清。

核对首次出现的平面连通阶数与纵深上界。

[Resume68.md](../Resume68.md) · [Resume72.md](../Resume72.md) · [Resume95.md](../Resume95.md) · [Resume111.md](../Resume111.md) · [Resume120.md](../Resume120.md) · [Resume122.md](../Resume122.md) · [Resume134.md](../Resume134.md) · [Winding189.md](../Winding189.md)

## PF

**平面配对、缺陷和交叉项**　相关轮次 15,75-76,99,104,144-146,189

共面性、端口顺序和缺陷扇区已有精确检验。非平面奇置换或交叉残差会破坏直接配对。

给出不同的端口或能逐阶抵消已知残差的新恒等式。

[sector-elimination.md](../sector-elimination.md) · [MarkedMatchgate15.md](../MarkedMatchgate15.md) · [Resume75.md](../Resume75.md) · [Resume104.md](../Resume104.md) · [Resume145.md](../Resume145.md) · [Defect189.md](../Defect189.md)

## INVERSE

**逆二点核、两点分隔与三臂**　相关轮次 85,87-92,194

88 已给逆矩阵的两点分隔、整张三臂图和无序每组负四，轴向每距负二十四。90 给最近邻前三阶。

将旧公式作为输入。新对象必须涉及不同支撑、全层汇总或附加观测。

[NoRange88.md](../NoRange88.md) · [NoRange88.lean](../NoRange88.lean) · [Resume88.md](../Resume88.md) · [Resume90.md](../Resume90.md) · [Cross92.md](../Cross92.md)

## CONTACT

**指定终点的三路计数**　相关轮次 91-92,194

91 有任意正坐标指定终点的计数、首碰和积分方程。92 有下一阶绕行和横弦。

新增内容应是对终点求和后的极限、额外阶或全模型中的新约束。

[Resume91.md](../Resume91.md) · [Port91.md](../Port91.md) · [Renewal91.py](../Renewal91.py) · [Resume92.md](../Resume92.md) · [Cross92.md](../Cross92.md)

## DIAGONAL

**体对角线自旋结构因子**　相关轮次 88,90-92,147,186,194-195

194 的同层求和和慢衰减为书面论证。Apply194.transfer 已验证从 PS=1 及 H 的温度方程到 R(x,0) 的非零方程，阶数可能降低。

195 已接入 S 的有限齐次欧拉方程。格点支撑和三路概率界尚未整体形式化。不能直接设 W 等于一。

[Direct194.md](../Direct194.md) · [Resume91.md](../Resume91.md) · [Dirichlet147.md](../Dirichlet147.md) · [Temperature186.md](../Temperature186.md) · [proof194/Chart.md](../proof194/Chart.md) · [proof194/Apply194.lean](../proof194/Apply194.lean) · [proof195/Euler.md](../proof195/Euler.md) · [proof195/Structure195.lean](../proof195/Structure195.lean)

## ARITH

**复温相位和二进制递推**　相关轮次 92-95,107-110,193-194

92 至 94 的相位与均匀六阶已完成书面推导，193 的同阶是复核，八阶另有增加量。194 证明数字传播部分。

只查不同温度阶、此前未证的接口或实际温度的延拓。

[Resume92.md](../Resume92.md) · [Resume94.md](../Resume94.md) · [Uniform193.md](../Uniform193.md) · [Eighth193.md](../Eighth193.md) · [Digital194.md](../Digital194.md) · [Green194.lean](../Green194.lean) · [Response194.lean](../Response194.lean)

## BESSEL

**返回走步和贝塞尔极限**　相关轮次 86,89-90,100-105,194

返回计数、二项式极限和平方恒等式已有。194 仅在真实绕圈余项和跨尺度独立性上另有内容。

固定距离、固定阶、逐系数极限以及一致极限不能混用。

[Return100.lean](../Return100.lean) · [Flight100.md](../Flight100.md) · [CoreLimit105.lean](../CoreLimit105.lean) · [BesselRank104.md](../BesselRank104.md) · [Wound194.lean](../Wound194.lean) · [Winding194.md](../Winding194.md)

## MOD

**扩域、链复形和模幂**　相关轮次 88,98,102-106,112-113,125,135,193

割码、模幂、有限域和算术张量已有不同结果。单个模数的规律不能直接提升到特征零。

说明需要的域、同余深度或可提升的独立性。

[Resume98.md](../Resume98.md) · [Resume105.md](../Resume105.md) · [Resume113.md](../Resume113.md) · [Resume125.md](../Resume125.md) · [Resume135.md](../Resume135.md) · [ATG193.md](../ATG193.md)

## POLES

**横向展开、极点和留数**　相关轮次 123-124,133-143

主极点、四键接触、六八阶留数及分叉支撑均已有记录。极点变量和真实温度不同。

只测试新的汇总抵消或能通过各向同性特化的命题。

[Resume123.md](../Resume123.md) · [Resume136.md](../Resume136.md) · [Resume138.md](../Resume138.md) · [Resume140.md](../Resume140.md) · [Resume142.md](../Resume142.md) · [Resume143.md](../Resume143.md)

## DIST

**键协方差的距离方程与反向传递**　相关轮次 146-149,174-179,186-187

147 的非 D 有限与 148 的微分超越针对距离生成变量，186 才改变微分变量。各结论保留原有假设。

固定了什么、微分哪个变量、测量自旋还是键必须逐项区分。

[Dirichlet147.md](../Dirichlet147.md) · [Isotropic148.md](../Isotropic148.md) · [InverseLimit148.md](../InverseLimit148.md) · [Resume174.md](../Resume174.md) · [Temperature186.md](../Temperature186.md) · [Resume187.md](../Resume187.md)

## TEMP

**距离权重特化及零距离障碍**　相关轮次 174-179,186-188,194

186 使用超越权重的单射性。187 的替代谱能匹配预先指定的有限局部数据，不能由此推出零距离超越。

必须给出在目标特化点仍非零的机制或绕开有限批反例的独立输入。

[Temperature186.md](../Temperature186.md) · [Match187.md](../Match187.md) · [Recover187.md](../Recover187.md) · [Direct194.md](../Direct194.md)

## RECON

**回返和主向量重建成本**　相关轮次 149-155

主根上下界和全向量重建下界的目标不同，回返路线已区分真实初态。

仅求一个读出时先检查反例是否要求重建全向量。

[Resume149.md](../Resume149.md) · [Resume150.md](../Resume150.md) · [Resume151.md](../Resume151.md) · [Resume153.md](../Resume153.md) · [Resume154.md](../Resume154.md) · [Resume155.md](../Resume155.md)

## CORNER

**角传递、守恒块与模式删减**　相关轮次 36-37,156-160,171-173

双行守恒与三行情况不同，删掉偶模式可导致真实主根变化。

区分精确不变子空间、自由端投影、可信误差近似。

[Resume37.md](../Resume37.md) · [Resume156.md](../Resume156.md) · [Resume158.md](../Resume158.md) · [Resume159.md](../Resume159.md) · [Resume172.md](../Resume172.md) · [Resume173.md](../Resume173.md)

## HALF

**周期格缩半与双粗格**　相关轮次 160-170,174-180

两份粗格带有联合约束。相同边缘分布或各自可解并不推出共同权重可分离。

必须刻画共享标志或给出可验证的耦合消元。

[Resume161.md](../Resume161.md) · [Resume166.md](../Resume166.md) · [Resume168.md](../Resume168.md) · [Coarse169.md](../Coarse169.md) · [Resume170.md](../Resume170.md) · [Resume175.md](../Resume175.md)

## SUBSEQ

**距离子列与温度换元**　相关轮次 174-180,185-186

完整等距子列的恢复与单一均匀温度替代是两个命题。两种换元在十八阶冲突。

换变量之前检查第一个已知不匹配项以及原命题的条件。

[Resume176.md](../Resume176.md) · [Resume177.md](../Resume177.md) · [Resume178.md](../Resume178.md) · [Resume180.md](../Resume180.md) · [Resume185.md](../Resume185.md) · [Routes186.md](../Routes186.md) · [Shell186Change.lean](../Shell186Change.lean)

## SHELL

**插点因子、共弦和两条行走**　相关轮次 180-185,190-191

182 已更正归一化漏项，184 和 185 推进两次换元，191 改按同终点路径计数。

用更正后的分母，对增加的几何类型先做最小检验。

[Resume181.md](../Resume181.md) · [Resume182.md](../Resume182.md) · [Resume184.md](../Resume184.md) · [Resume185.md](../Resume185.md) · [Resume191.md](../Resume191.md)

## FOUR

**零距离四点带和全距离公式**　相关轮次 187-189

188 已求出 776 和全距离二次式。189 从独立格点路线恢复部分旧输入，另给下一阶和六次式。

旧数只作回归测试，比较新的层级、依赖关系或阶数上界。

[Recover187.md](../Recover187.md) · [Band188.md](../Band188.md) · [Short188.md](../Short188.md) · [Distance188.md](../Distance188.md) · [Projection189.md](../Projection189.md) · [Resume189.md](../Resume189.md)

## DIM

**先解任意维再降到三维**　相关轮次 183,189-193

190 有维数插值的收敛障碍，191 和 192 给出特定行走与外场变换。

须给能跨阶使用的维数估计或避免已发现的收敛问题。

[Dimension190.md](../Dimension190.md) · [Resume190.md](../Resume190.md) · [Resume191.md](../Resume191.md) · [Legendre192.md](../Legendre192.md)

## CIRCUIT

**周期盒的有界代数选根**　相关轮次 14,33,77-78,97,133,169,194

有限截面专门化的主根次数和 194 的跨尺寸选根限制各有前提。后者的域扩张消元已分段验证，绕圈和独立性未整体形式化。

必须先核对读出是逐盒精确量还是无限格单值，是否允许随尺寸增长的输入。

[PerronDegree14.md](../PerronDegree14.md) · [Resume97.md](../Resume97.md) · [Resume133.md](../Resume133.md) · [Winding194.md](../Winding194.md) · [Output194.lean](../Output194.lean)

## LITERATURE

**文献结论和形式化边界**　相关轮次 11-16,24,39-40,59,74,84,135-136

已有历史审查和各向异性结果的范围说明。不能将变量独立时的超越结论直接限制到对角线。

先比对已经查到的版本和适用域。只有新版本或具体缺口才需要重查。

[LiteratureAudit59.md](../LiteratureAudit59.md) · [HistoricalAudit74.md](../HistoricalAudit74.md) · [SolutionHistory84.md](../SolutionHistory84.md) · [Resume135.md](../Resume135.md) · [Resume136.md](../Resume136.md)

## LEAN

**形式化证据分类**　相关轮次 1-203

脚本行号、编码、缓存、资源和未证数学假设分开记录。相同命题文字可能指向不同的有限计算。

先读源文件中第一个诊断和原定理假设，能直接导入则不另证。

[LeanAudit39.md](../LeanAudit39.md) · [ProofGapIndex39.md](../ProofGapIndex39.md) · [Simulation40.md](../Simulation40.md) · [Audit194.py](../Audit194.py)

## ZEROLOCAL

**已有零场表示与逐项收敛**　相关轮次 190,192,196-197

190 的双表已有全温一致绝对收敛。192 的最近邻外场夹界、196 的固定换元普通和、197 的另一列绝对和使用不同系数。

只重求一个收敛表示没有新增量。先指出可算输入、误差速度、区域或求和顺序改变了什么。

[Prefix190.md](../Prefix190.md) · [Field192.md](../Field192.md) · [proof196/Sech.md](../proof196/Sech.md) · [proof197/Log.md](../proof197/Log.md)

## HARDLOCK

**硬约束与非均匀删键比较**　相关轮次 105,192,198,203

105 双副本展开。198 第 1、2 节已有整组锁定增益比较，第 4 节有删键精确式。203 的硬锁列表只补机证。

同一锁键上界不重证。只在真实耦合范围或需要处理的随机选择规律发生变化时接续。

[Double105.lean](../Double105.lean) · [proof198/Lock.md](../proof198/Lock.md) · [proof198/Cut198.lean](../proof198/Cut198.lean) · [proof198/Gain198.lean](../proof198/Gain198.lean) · [proof203/Gain203.lean](../proof203/Gain203.lean) · [research/REVIEW-203.md](../research/REVIEW-203.md)

## POSITIVITY

**异号相关系数和梯形图**　相关轮次 196,199-200

199 排除前缀留数充分条件，链和镜像双星保有全阶正性。200 已覆盖相关端点和任意长度的梯形末端。

只增加梯形长度无判别力。多个旧邻居或内部横键尚未覆盖。

[proof196/Sech.md](../proof196/Sech.md) · [proof199/Moments.md](../proof199/Moments.md) · [proof200/Rails.md](../proof200/Rails.md) · [proof200/Rails200.lean](../proof200/Rails200.lean)

## LOCALMOD

**反射自由盒及零场局部律**　相关轮次 20,27-28,136,201

27 已有 DSS 反射和倍增。201 将盒误差 108/R、热响应和 9100√ΔK 的左侧模接到局部事件。

不得重做单镜。物理红外输入、FK 构造、完整形式化及临界右侧仍有缺口。

[Octa27.md](../Octa27.md) · [Infrared20.md](../Infrared20.md) · [GibbsCap28.lean](../GibbsCap28.lean) · [LebowitzPairs136.lean](../LebowitzPairs136.lean) · [proof201/Modulus.md](../proof201/Modulus.md) · [proof201/Join201.lean](../proof201/Join201.lean)

## FEJER

**高场系数重排与最近邻误差**　相关轮次 192,196,201-202

原始八阶系数出自 192。196 和 202 的换算不是独立枚举。202 由根矩换权和左割线给出 N=M³ 时最近邻 783/M 上界。

不重算旧系数。只做适用范围、输入规模或误差的实际改进。

[Field192.md](../Field192.md) · [Bracket192.lean](../Bracket192.lean) · [proof196/Cubic196.json](../proof196/Cubic196.json) · [proof202/Fejer.md](../proof202/Fejer.md) · [proof202/Bridge202.lean](../proof202/Bridge202.lean)

## QUENCHED

**平移图案的随机锁定**　相关轮次 198,201-203

203 复用 198 的锁键比较、201 温度模和 202 的高场尾界。已得到固定偶数点的图案高场阶数误差 O_A(N^(-1/3))。

并未改进 201 按自旋数计的幂次。重开需要同输入较低代价或不再依赖任意大形状。

[research/REVIEW-203.md](../research/REVIEW-203.md) · [proof198/Lock.md](../proof198/Lock.md) · [proof201/Modulus.md](../proof201/Modulus.md) · [proof202/Fejer.md](../proof202/Fejer.md) · [proof203/Charge203.lean](../proof203/Charge203.lean) · [proof203/Translate203.lean](../proof203/Translate203.lean) · [proof203/Quenched.md](../proof203/Quenched.md) · [research/METHODS-203.md](../research/METHODS-203.md)

## RETURN

**消元后仍需完整反馈核**　相关轮次 42,76,120,150-151

同截面时 76 与 120 的完整矩阵仅差转置及真空因子。150 回返的无截断版本是 Schur 补。

若回返权仍通过截面增长的块生成，不再作为独立求解路线。

[research/METHODS-203.md](../research/METHODS-203.md) · [Resume76.md](../Resume76.md) · [Resume120.md](../Resume120.md) · [Resume150.md](../Resume150.md) · [Renewal151.md](../Renewal151.md)

## CHANGE

**可逆换元与共同代价**　相关轮次 192,196-197,201-203

196 与 197 的换表逐阶可逆。201 自由盒在 M³ 个自旋预算下已有 648 C(k,2)/M。

新方案要说明减少了哪条未知序列、同口径代价或假设。参照 192、198、201 的直接截断。

[research/METHODS-203.md](../research/METHODS-203.md) · [research/CompareMethods.lean](../research/CompareMethods.lean) · [proof196/Sech.md](../proof196/Sech.md) · [proof197/Log.md](../proof197/Log.md) · [proof201/Modulus.md](../proof201/Modulus.md) · [proof203/Quenched.md](../proof203/Quenched.md)

## RIM

**低温整段系数和混合偏导数**　相关轮次 148,186,204

纵横独立的三维零场低温压强，首个非零梯度行会迫使四角分拆系数满足线性递推。文献极限与一般分析输入下排除混合代数偏微分关系。固定非零场分母法已有文献。

Q=V 会合并各行，无法套到均匀压强。不能重复只看最高次项或再归一化分拆母函数。先核对旧版与这三个明确外部输入。

[proof204/Rim.md](../proof204/Rim.md) · [proof204/Pressure204.lean](../proof204/Pressure204.lean) · [proof204/Box204.lean](../proof204/Box204.lean) · [MovingPole148.lean](../MovingPole148.lean) · [Shell186Minimal.lean](../Shell186Minimal.lean) · [research/ROUTES.md](../research/ROUTES.md)

## STACKS

**固定纵向权重下的多层余项**　相关轮次 44,135,186,204-205

固定纵向非零非单位根，控制多层余项，利用复共轭或有限赋值与偶数峰值判据排除横向代数微分方程。平面输入、构型编码与数域转移仍含纸笔步骤。

不能代入Q=V。重开需要等耦合后仍可分离的信息，或明确补齐尚未形式化的桥梁。

[proof205/Stacks.md](../proof205/Stacks.md) · [proof205/ODE205.lean](../proof205/ODE205.lean) · [proof205/Pool205.lean](../proof205/Pool205.lean) · [proof204/Rim.md](../proof204/Rim.md)

## CUBICDIM

**等耦合模二导数乘积的三次增长**　相关轮次 89,135,143,148,206

依Li等D.6–9和Taylor输入，等温原始归一化导数乘积的模二维数上下均为N三次。对合迹和极点余类补全给线性预算。13个模块给出条件机证。

单靠原空间和E.1无法排除压强三阶。新增信息必须不在原始空间内，或有更强的方程上限，不能把模二上界搬到特征零。

[proof206/Cubic.md](../proof206/Cubic.md) · [proof206/Binary206.lean](../proof206/Binary206.lean) · [proof206/Tower206.lean](../proof206/Tower206.lean) · [proof206/Link206.lean](../proof206/Link206.lean) · [proof206/Trace206.lean](../proof206/Trace206.lean) · [proof206/Height206.lean](../proof206/Height206.lean)

## JOINT

**原配分函数的非线性二阶障碍及两个压强的联合独立**　相关轮次 186,194,206-207

依Li等的模二与对数分母输入，G、G′、G″、F、P在C(z)上代数独立。额外单位幂乘出4d⁴项，与二阶方程下194代数运算的三次界矛盾。有限个原函数的整数线性检验已机证。

加上G时，不能把四次下界用于H″的排除。H满足二阶并不使G代数。若看余位，98和105已处理轴向模8，106给模16折叠。先核对旧版。

[proof207/Joint.md](../proof207/Joint.md) · [proof207/Five207.lean](../proof207/Five207.lean) · [proof207/Jets207.lean](../proof207/Jets207.lean) · [proof207/Bridge207.lean](../proof207/Bridge207.lean) · [proof207/Primitive207.lean](../proof207/Primitive207.lean) · [proof206/Cubic.md](../proof206/Cubic.md)

## SATJET

**能量二阶方程的饱和模二有限扩张判据与首个高位定位**　相关轮次 98,105-106,136,206-208

H若满足二阶方程，任意整提升约化后的分式域相对旧模二塔只能有限扩张。真实zH/4模二满足A²+A=z⁴/(1+z)⁶，生成原来的L₂。

不得把首位当作新扩张。下一位须保留98、106的三维修正。单个有限扩张不能证明压强三阶排除。

[proof208/Saturation.md](../proof208/Saturation.md) · [proof208/Index208.lean](../proof208/Index208.lean) · [proof208/First208.lean](../proof208/First208.lean) · [proof208/Center208.lean](../proof208/Center208.lean) · [proof208/Orbit208.lean](../proof208/Orbit208.lean) · [Resume106.md](../Resume106.md)

## RETURN16

**真实最近邻模16的全阶消元与第二个二进高位**　相关轮次 98,105-106,135-136,208-209

v=z²/(1-z²)下，zH/4≡D(v²)+D(v³)+2(D(v⁷)+v²+v³) mod4。含7的项与进位结合，第二位生成L₄。有限表至46阶。全阶推导含纸笔步骤。

省掉交叉项错在最近邻11阶，有限层交叉错在19阶。未跳出旧塔。高位扩展应先防止重新引入随源变化的禁点逆矩阵。

[proof209/Return.md](../proof209/Return.md) · [proof209/Readout209.lean](../proof209/Readout209.lean) · [proof209/Green209.lean](../proof209/Green209.lean) · [proof209/Trace209.lean](../proof209/Trace209.lean) · [proof209/Check209.py](../proof209/Check209.py) · [proof208/Saturation.md](../proof208/Saturation.md)

## CONTACTALL

**有限源任意二进精度的有理常数项解及收敛界**　相关轮次 105,184,196,208-210

自由格林核吸收全部单步。每次修正含2z²，k阶最多m+3k段，任意有限源系数模2^r自动，饱和域S在基域上代数。|z|≤1/20尾界为4^m/2^r。部分步骤为纸笔证明。

不能用单个超越余数。仍须比较整个S相对R的次数或构造解析延拓，不能把每一位的自动性当作特征零代数性。

[proof210/Contact.md](../proof210/Contact.md) · [proof210/Contact210.lean](../proof210/Contact210.lean) · [proof210/History210.lean](../proof210/History210.lean) · [proof210/Resolvent210.lean](../proof210/Resolvent210.lean) · [proof210/Constraints210.lean](../proof210/Constraints210.lean) · [proof210/Capacity210.lean](../proof210/Capacity210.lean) · [proof210/Cartier210.lean](../proof210/Cartier210.lean) · [proof210/Frobenius210.lean](../proof210/Frobenius210.lean) · [proof210/Test210.py](../proof210/Test210.py)

## GHOST

**单格林核、二进鬼分量及可逆温度抽取**　相关轮次 169,206,209-211

G和单核A模二相等。n=2^a m的zH系数模2^(a+1)由单核B给出。该组信息可逆恢复模二G。缺一位由U+dU²控制，至46阶的表中符合理性修正。

不加修正的下一位在n=2即错。212另查G/A的模四修正，不能借二进极限宣布实数闭式。

[proof211/Ghost.md](../proof211/Ghost.md) · [proof211/Euler211.lean](../proof211/Euler211.lean) · [proof211/Tower211.lean](../proof211/Tower211.lean) · [proof211/Lead211.lean](../proof211/Lead211.lean) · [proof211/Inverse211.lean](../proof211/Inverse211.lean) · [proof211/Test211.py](../proof211/Test211.py)

## MODFOUR

**单圈降维、三维配分函数模四与能量的再一位**　相关轮次 98,106,133,189,210-212

G₃≡(1+z²)/(1−z²)·(1+z)³Φ₃(√z/(1+z)) mod4。逐边平方部分是偶图，唯一圈偏差在模二降为二维。能量n=2^a m项模2^(a+2)由单个格林核给出，部分纸笔。

直接多升一位首错n=3；首个偶项n=4。再求模八须管理顶点、多圈、删圈子式与奇根的额外位。不能重复未修正的猜测。

[proof212/Plane.md](../proof212/Plane.md) · [proof212/Parity212.lean](../proof212/Parity212.lean) · [proof212/Cycles212.lean](../proof212/Cycles212.lean) · [proof212/Symmetry212.lean](../proof212/Symmetry212.lean) · [proof212/Central212.lean](../proof212/Central212.lean) · [proof212/Square212.lean](../proof212/Square212.lean) · [proof212/Bridge212.lean](../proof212/Bridge212.lean) · [proof212/Test212.py](../proof212/Test212.py)
