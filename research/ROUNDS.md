# 第 1–227 轮研究入口

同一轮可能有多个分支。这里选一个便于追溯的入口，跨轮比较见[主题与边界](TOPICS.md)。早期专题从分割编号回溯，未给早期通用模块强行标定轮次。

最早的模型、切面和消元还可直查 [Ising.lean](../Ising.lean)、[Lattice.lean](../Lattice.lean)、[Decimation.lean](../Decimation.lean)、[tilted-recursion.md](../tilted-recursion.md)、[connected-seam.md](../connected-seam.md)、[RESEARCH-STATE.md](../RESEARCH-STATE.md)。旧稿中的当时计划和额度只作历史记录。

| 轮次 | 研究对象及开题依据 | 可对照的主题 |
|---:|---|---|
| 1 | [两套错开一格的单位立方](../PartitionDesign.md) | [BASIC](TOPICS.md#basic) · [SLANT](TOPICS.md#slant) · [WIND](TOPICS.md#wind) · [SHAPE](TOPICS.md#shape) |
| 2 | [错层立方的共面和穿心接口](../PartitionDesign2.md) | [BASIC](TOPICS.md#basic) · [SLANT](TOPICS.md#slant) · [WIND](TOPICS.md#wind) · [SHAPE](TOPICS.md#shape) |
| 3 | [不交八点砖的压力界](../BrickBasis3.md) | [SLANT](TOPICS.md#slant) · [WIND](TOPICS.md#wind) · [SHAPE](TOPICS.md#shape) · [BOUNDS](TOPICS.md#bounds) |
| 4 | [多边形气体及形状](../PolygonGas4.md) | [SLANT](TOPICS.md#slant) · [WIND](TOPICS.md#wind) · [SHAPE](TOPICS.md#shape) · [BOUNDS](TOPICS.md#bounds) |
| 5 | [允许共点的连通分量](../ContactGas5.md) | [SLANT](TOPICS.md#slant) · [WIND](TOPICS.md#wind) · [SHAPE](TOPICS.md#shape) · [BOUNDS](TOPICS.md#bounds) |
| 6 | [斜截面双覆盖和菱形管](../DiamondTube6.md) | [SLANT](TOPICS.md#slant) · [WIND](TOPICS.md#wind) · [SHAPE](TOPICS.md#shape) · [BOUNDS](TOPICS.md#bounds) |
| 7 | [斜截面管](../SlantedTube7.md) | [SLANT](TOPICS.md#slant) · [WIND](TOPICS.md#wind) · [SHAPE](TOPICS.md#shape) · [BOUNDS](TOPICS.md#bounds) |
| 8 | [倾斜管与切口](../TiltedTube8.md) | [SLANT](TOPICS.md#slant) · [WIND](TOPICS.md#wind) · [SHAPE](TOPICS.md#shape) · [BOUNDS](TOPICS.md#bounds) |
| 9 | [六边形管](../HexTube9.md) | [SLANT](TOPICS.md#slant) · [WIND](TOPICS.md#wind) · [SHAPE](TOPICS.md#shape) · [BOUNDS](TOPICS.md#bounds) |
| 10 | [斜层的不定向滑移接缝](../GlideTube10.md) | [SLANT](TOPICS.md#slant) · [WIND](TOPICS.md#wind) · [SHAPE](TOPICS.md#shape) · [BOUNDS](TOPICS.md#bounds) |
| 11 | [非周期菱形链及可见模式](../AperiodicDiamonds11.md) | [SHAPE](TOPICS.md#shape) · [BOUNDS](TOPICS.md#bounds) · [SHARED](TOPICS.md#shared) · [LITERATURE](TOPICS.md#literature) |
| 12 | [方格链的转向字](../WordRibbon12b.md) | [SHAPE](TOPICS.md#shape) · [SHARED](TOPICS.md#shared) · [LITERATURE](TOPICS.md#literature) |
| 13 | [三链与共享项](../TripleRibbon13b.md) | [SHAPE](TOPICS.md#shape) · [SHARED](TOPICS.md#shared) · [LITERATURE](TOPICS.md#literature) |
| 14 | [主根次数与有限域检验](../PerronDegree14.md) | [SHAPE](TOPICS.md#shape) · [SHARED](TOPICS.md#shared) · [WIDTH](TOPICS.md#width) · [CIRCUIT](TOPICS.md#circuit) · [LITERATURE](TOPICS.md#literature) |
| 15 | [带标记匹配门](../MarkedMatchgate15.md) | [SHAPE](TOPICS.md#shape) · [SHARED](TOPICS.md#shared) · [PF](TOPICS.md#pf) · [LITERATURE](TOPICS.md#literature) |
| 16 | [不接触小块的组合](../BundledBlocks16.md) | [SHAPE](TOPICS.md#shape) · [SHARED](TOPICS.md#shared) · [LITERATURE](TOPICS.md#literature) |
| 17 | [因果插点与主增长率](../CausalPerron17.md) | [BOUNDS](TOPICS.md#bounds) · [CAUSAL](TOPICS.md#causal) · [WIDTH](TOPICS.md#width) |
| 18 | [两个端点量不足以闭合](../CausalClosure18.md) | [CAUSAL](TOPICS.md#causal) |
| 19 | [加入对角二点量](../CausalTriple19.md) | [CAUSAL](TOPICS.md#causal) · [OCTA](TOPICS.md#octa) |
| 20 | [四点残差和有限截面](../CausalResidual20.md) | [CAUSAL](TOPICS.md#causal) · [OCTA](TOPICS.md#octa) · [WIDTH](TOPICS.md#width) · [LOCALMOD](TOPICS.md#localmod) |
| 21 | [扩大截面与宽度障碍](../CausalWidth21.md) | [SHAPE](TOPICS.md#shape) · [SHARED](TOPICS.md#shared) · [CAUSAL](TOPICS.md#causal) |
| 22 | [八面体、FK 端口和分割复盘](../Priority22.md) | [WIND](TOPICS.md#wind) · [SHAPE](TOPICS.md#shape) · [BOUNDS](TOPICS.md#bounds) · [SHARED](TOPICS.md#shared) · [CAUSAL](TOPICS.md#causal) · [OCTA](TOPICS.md#octa) · [FK](TOPICS.md#fk) |
| 23 | [扭转平均与三梳形](../OctaTwist23.md) | [WIND](TOPICS.md#wind) · [OCTA](TOPICS.md#octa) · [FK](TOPICS.md#fk) |
| 24 | [逐行割与消项文献树](../RowCuts24.md) | [WIND](TOPICS.md#wind) · [OCTA](TOPICS.md#octa) · [FK](TOPICS.md#fk) · [RG](TOPICS.md#rg) · [LITERATURE](TOPICS.md#literature) |
| 25 | [混合外推和修正张量](../Octa25.md) | [BOUNDS](TOPICS.md#bounds) · [OCTA](TOPICS.md#octa) · [FK](TOPICS.md#fk) |
| 26 | [第二个壁、接缝管与梳形](../Octa26.md) | [BOUNDS](TOPICS.md#bounds) · [OCTA](TOPICS.md#octa) · [FK](TOPICS.md#fk) |
| 27 | [端帽和临界外推的条件性](../CriticalShell27.md) | [BOUNDS](TOPICS.md#bounds) · [OCTA](TOPICS.md#octa) · [FK](TOPICS.md#fk) · [RG](TOPICS.md#rg) · [LOCALMOD](TOPICS.md#localmod) |
| 28 | [八面体外推与正规形坐标](../Resume28.md) | [OCTA](TOPICS.md#octa) · [RG](TOPICS.md#rg) · [LOCALMOD](TOPICS.md#localmod) |
| 29 | [真实格边归类与截面反馈](../Resume29.md) | [OCTA](TOPICS.md#octa) · [RG](TOPICS.md#rg) |
| 30 | [二乘三截面和试探向量](../Resume30.md) | [WIDTH](TOPICS.md#width) · [WHEEL](TOPICS.md#wheel) |
| 31 | [宽度扩展与辅助自旋](../Resume31.md) | [WIDTH](TOPICS.md#width) · [WHEEL](TOPICS.md#wheel) · [BAND](TOPICS.md#band) |
| 32 | [谱配对与轮图](../Resume32.md) | [WIDTH](TOPICS.md#width) · [WHEEL](TOPICS.md#wheel) · [BAND](TOPICS.md#band) |
| 33 | [定向接缝和中心臂约束](../Resume33.md) | [WIDTH](TOPICS.md#width) · [WHEEL](TOPICS.md#wheel) · [BAND](TOPICS.md#band) · [CIRCUIT](TOPICS.md#circuit) |
| 34 | [长返回与列拼接](../Resume34.md) | [WIDTH](TOPICS.md#width) · [WHEEL](TOPICS.md#wheel) · [BAND](TOPICS.md#band) |
| 35 | [双行的全宽首个反馈](../Resume35.md) | [WIDTH](TOPICS.md#width) · [BAND](TOPICS.md#band) |
| 36 | [有理母函数与跨宽度新模式](../Resume36.md) | [WIDTH](TOPICS.md#width) · [BAND](TOPICS.md#band) · [CORNER](TOPICS.md#corner) |
| 37 | [双行六阶和自由端](../Resume37.md) | [WIDTH](TOPICS.md#width) · [BAND](TOPICS.md#band) · [CORNER](TOPICS.md#corner) |
| 38 | [集体激发与四臂项](../Resume38.md) | [WHEEL](TOPICS.md#wheel) · [BAND](TOPICS.md#band) · [COLLECT](TOPICS.md#collect) |
| 39 | [集体模式、宽度规律和形式化缺口](../Resume39.md) | [BAND](TOPICS.md#band) · [COLLECT](TOPICS.md#collect) · [LITERATURE](TOPICS.md#literature) |
| 40 | [模拟对照和表示类限制](../Resume40.md) | [COLLECT](TOPICS.md#collect) · [LITERATURE](TOPICS.md#literature) · [PINCLOUD](TOPICS.md#pincloud) |
| 41 | [六个端点与整管主态](../Resume41.md) | [COLLECT](TOPICS.md#collect) |
| 42 | [单柱谱消元与隐态延迟](../Resume42.md) | [BAND](TOPICS.md#band) · [COLLECT](TOPICS.md#collect) · [RETURN](TOPICS.md#return) |
| 43 | [原始集体激发的密度限制](../Resume43.md) | [BAND](TOPICS.md#band) · [COLLECT](TOPICS.md#collect) |
| 44 | [固定阶谱增长和直线子族](../Resume44.md) | [BAND](TOPICS.md#band) · [COLLECT](TOPICS.md#collect) · [LOW](TOPICS.md#low) · [STACKS](TOPICS.md#stacks) |
| 45 | [无弦圈、分叉点和单次额外区间](../Resume45.md) | [LOW](TOPICS.md#low) |
| 46 | [外柱最早进入真空归一化的位置](../Resume46.md) | [LOW](TOPICS.md#low) |
| 47 | [外壳到达后的第一反馈](../Resume47.md) | [LOW](TOPICS.md#low) |
| 48 | [有限截面的横向倒数变换](../Resume48.md) | [LOW](TOPICS.md#low) |
| 49 | [直字符串的精确集体模式](../Resume49.md) | [LOW](TOPICS.md#low) |
| 50 | [终点形状求和后保留的量](../Resume50.md) | [LOW](TOPICS.md#low) |
| 51 | [体平面观测与单方向压力](../Resume51.md) | [LOW](TOPICS.md#low) |
| 52 | [完整四臂星的重求和](../Resume52.md) | [WHEEL](TOPICS.md#wheel) |
| 53 | [十字中心的所有游程](../Resume53.md) | [WHEEL](TOPICS.md#wheel) |
| 54 | [两十字相接与主根次数](../Resume54.md) | [WIDTH](TOPICS.md#width) · [WHEEL](TOPICS.md#wheel) |
| 55 | [十字链的空间压缩](../Resume55.md) | [WHEEL](TOPICS.md#wheel) |
| 56 | [棋盘柱的均温消元](../Resume56.md) | [DECIMATE](TOPICS.md#decimate) · [RAYPAIR](TOPICS.md#raypair) |
| 57 | [指数七的立方格抽样](../Resume57.md) | [DECIMATE](TOPICS.md#decimate) |
| 58 | [抽样后的首批均匀相互作用](../Resume58.md) | [DECIMATE](TOPICS.md#decimate) · [PORTBITS](TOPICS.md#portbits) · [PINCLOUD](TOPICS.md#pincloud) |
| 59 | [十六自旋项与历史文献](../Resume59.md) | [DECIMATE](TOPICS.md#decimate) · [LITERATURE](TOPICS.md#literature) |
| 60 | [自由端激发的模式数量](../Resume60.md) | [BAND](TOPICS.md#band) |
| 61 | [主根方程中的界面高度](../Resume61.md) | [LOW](TOPICS.md#low) |
| 62 | [装饰高度扇区和反馈](../Resume62.md) | [LOW](TOPICS.md#low) |
| 63 | [排除两个真空后的棋盘消元](../Resume63.md) | [DECIMATE](TOPICS.md#decimate) |
| 64 | [重叠星形与一致截断的反例](../Resume64.md) | [DECIMATE](TOPICS.md#decimate) |
| 65 | [周期复本和实际有限扇区](../Resume65.md) | [SLAB](TOPICS.md#slab) |
| 66 | [双副本接缝的全温排序](../Resume66.md) | [SLAB](TOPICS.md#slab) |
| 67 | [第一层真正的三维壳](../Resume67.md) | [SLAB](TOPICS.md#slab) |
| 68 | [从关联平面恢复主根方程](../Resume68.md) | [SLAB](TOPICS.md#slab) |
| 69 | [同色插入与平面矩阵元](../Resume69.md) | [SLAB](TOPICS.md#slab) |
| 70 | [源扇区的聚合](../Resume70.md) | [SLAB](TOPICS.md#slab) |
| 71 | [无谱隙假设的边界夹界](../Resume71.md) | [SLAB](TOPICS.md#slab) |
| 72 | [固定超额阶求和纵向跨度](../Resume72.md) | [SLAB](TOPICS.md#slab) |
| 73 | [连通首个超额壳](../Resume73.md) | [SLAB](TOPICS.md#slab) |
| 74 | [两平面共享一个界面与历史审查](../Resume74.md) | [SLAB](TOPICS.md#slab) · [LITERATURE](TOPICS.md#literature) |
| 75 | [删键平面公式和四点缺项](../Resume75.md) | [SLANT](TOPICS.md#slant) · [PF](TOPICS.md#pf) |
| 76 | [六点反馈及可剔除的集体模式](../Resume76.md) | [SLANT](TOPICS.md#slant) · [PF](TOPICS.md#pf) · [RETURN](TOPICS.md#return) |
| 77 | [三乘四管、不可约性和根式](../Resume77.md) | [WIDTH](TOPICS.md#width) · [CIRCUIT](TOPICS.md#circuit) |
| 78 | [主配对和的精确代数门槛](../Resume78.md) | [WIDTH](TOPICS.md#width) · [CIRCUIT](TOPICS.md#circuit) |
| 79 | [无限格局部相关与自避路径](../Resume79.md) | [BASIC](TOPICS.md#basic) · [CAUSAL](TOPICS.md#causal) · [RAYPAIR](TOPICS.md#raypair) |
| 80 | [三角端口和六点反馈](../Resume80.md) | [SLANT](TOPICS.md#slant) |
| 81 | [斜切面边环、十点反馈与秩](../Resume81.md) | [SLANT](TOPICS.md#slant) |
| 82 | [首个内部点和周界截断](../Resume82.md) | [SLANT](TOPICS.md#slant) |
| 83 | [斜截面稀疏截断与主根](../Resume83.md) | [SLANT](TOPICS.md#slant) |
| 84 | [斜切面两层、三层与求解史](../Resume84.md) | [SLANT](TOPICS.md#slant) · [LITERATURE](TOPICS.md#literature) |
| 85 | [从斜界面到三维自旋二点](../Resume85.md) | [BASIC](TOPICS.md#basic) · [SLANT](TOPICS.md#slant) · [COLLECT](TOPICS.md#collect) · [INVERSE](TOPICS.md#inverse) |
| 86 | [固定展开阶数下的全距离消元](../Resume86.md) | [COLLECT](TOPICS.md#collect) · [BESSEL](TOPICS.md#bessel) |
| 87 | [奇谱带八阶动量分裂](../Resume87.md) | [COLLECT](TOPICS.md#collect) · [INVERSE](TOPICS.md#inverse) |
| 88 | [椭圆周期、谱曲面、逆核三臂](../Resume88.md) | [BASIC](TOPICS.md#basic) · [COLLECT](TOPICS.md#collect) · [INVERSE](TOPICS.md#inverse) · [DIAGONAL](TOPICS.md#diagonal) · [MOD](TOPICS.md#mod) |
| 89 | [横向谐波的周期约化](../Resume89.md) | [COLLECT](TOPICS.md#collect) · [INVERSE](TOPICS.md#inverse) · [BESSEL](TOPICS.md#bessel) · [CUBICDIM](TOPICS.md#cubicdim) |
| 90 | [逆核与移动距离变量的收敛](../Resume90.md) | [COLLECT](TOPICS.md#collect) · [INVERSE](TOPICS.md#inverse) · [DIAGONAL](TOPICS.md#diagonal) · [BESSEL](TOPICS.md#bessel) |
| 91 | [三条最短路、不交计数和接触积分](../Resume91.md) | [COLLECT](TOPICS.md#collect) · [INVERSE](TOPICS.md#inverse) · [CONTACT](TOPICS.md#contact) · [DIAGONAL](TOPICS.md#diagonal) |
| 92 | [复温二次相位与三臂次阶](../Resume92.md) | [INVERSE](TOPICS.md#inverse) · [CONTACT](TOPICS.md#contact) · [DIAGONAL](TOPICS.md#diagonal) · [ARITH](TOPICS.md#arith) |
| 93 | [复温键扰动、六阶分类与零点](../Resume93.md) | [ARITH](TOPICS.md#arith) |
| 94 | [复温点的均匀六阶响应](../Resume94.md) | [ARITH](TOPICS.md#arith) |
| 95 | [四层的二维相关平方和](../Resume95.md) | [SLAB](TOPICS.md#slab) · [ARITH](TOPICS.md#arith) |
| 96 | [三维斜传递跨缝模式](../Resume96.md) | [SLANT](TOPICS.md#slant) |
| 97 | [斜管的根式与主增长率](../Resume97.md) | [SLANT](TOPICS.md#slant) · [WIDTH](TOPICS.md#width) · [CIRCUIT](TOPICS.md#circuit) |
| 98 | [扩域和算术检验](../Resume98.md) | [MOD](TOPICS.md#mod) · [SATJET](TOPICS.md#satjet) · [RETURN16](TOPICS.md#return16) · [MODFOUR](TOPICS.md#modfour) |
| 99 | [一维链和二维层组成的三维相关](../Resume99.md) | [SLAB](TOPICS.md#slab) · [PF](TOPICS.md#pf) |
| 100 | [贝塞尔窗口、复零点及多源传递](../Resume100.md) | [WIND](TOPICS.md#wind) · [BESSEL](TOPICS.md#bessel) |
| 101 | [复零点的适用边界](../Resume101.md) | [BESSEL](TOPICS.md#bessel) · [CUMTRUNC](TOPICS.md#cumtrunc) · [PORTBITS](TOPICS.md#portbits) |
| 102 | [带标记绕行的代数母函数](../Resume102.md) | [BESSEL](TOPICS.md#bessel) · [MOD](TOPICS.md#mod) |
| 103 | [单方向全阶求和和双向退步](../Resume103.md) | [BESSEL](TOPICS.md#bessel) · [MOD](TOPICS.md#mod) · [PINCLOUD](TOPICS.md#pincloud) |
| 104 | [三源行列式和四面体不可消项](../Resume104.md) | [PF](TOPICS.md#pf) · [BESSEL](TOPICS.md#bessel) · [MOD](TOPICS.md#mod) |
| 105 | [轴向相关的模八降维](../Resume105.md) | [BESSEL](TOPICS.md#bessel) · [MOD](TOPICS.md#mod) · [HARDLOCK](TOPICS.md#hardlock) · [SATJET](TOPICS.md#satjet) · [RETURN16](TOPICS.md#return16) · [CONTACTALL](TOPICS.md#contactall) · [COVORDER](TOPICS.md#covorder) · [TORUSCAP](TOPICS.md#toruscap) |
| 106 | [反射和四位系数](../Resume106.md) | [MOD](TOPICS.md#mod) · [SATJET](TOPICS.md#satjet) · [RETURN16](TOPICS.md#return16) · [MODFOUR](TOPICS.md#modfour) |
| 107 | [特殊复温的整面联合权重](../Resume107.md) | [ARITH](TOPICS.md#arith) |
| 108 | [两层响应及实温面积项](../Resume108.md) | [ARITH](TOPICS.md#arith) |
| 109 | [任意阶配对相位与钉扎盒](../Resume109.md) | [ARITH](TOPICS.md#arith) |
| 110 | [钉扎完全平方和解钉负权](../Resume110.md) | [ARITH](TOPICS.md#arith) |
| 111 | [正实温度的消层与二维零场](../Resume111.md) | [SLAB](TOPICS.md#slab) |
| 112 | [格点的胞腔和割码表示](../Resume112.md) | [MOD](TOPICS.md#mod) |
| 113 | [割码可合并性](../Resume113.md) | [MOD](TOPICS.md#mod) |
| 114 | [自由端可见模式](../Resume114.md) | [BAND](TOPICS.md#band) |
| 115 | [四乘四管的最后四阶差异](../Resume115.md) | [WIDTH](TOPICS.md#width) · [BAND](TOPICS.md#band) |
| 116 | [主向量中的远点二体项](../Resume116.md) | [BAND](TOPICS.md#band) |
| 117 | [任意纵深求和](../Resume117.md) | [BAND](TOPICS.md#band) · [SLAB](TOPICS.md#slab) |
| 118 | [双行主向量跨尺度递推](../Resume118.md) | [BAND](TOPICS.md#band) · [SLAB](TOPICS.md#slab) |
| 119 | [首条重复缝与四自旋块](../Resume119.md) | [SLAB](TOPICS.md#slab) |
| 120 | [平面连通协方差消去主向量](../Resume120.md) | [SLAB](TOPICS.md#slab) · [RETURN](TOPICS.md#return) |
| 121 | [正矩的宽度递推和面误差](../Resume121.md) | [SLAB](TOPICS.md#slab) |
| 122 | [薄板剩余传播与单平面磁化率](../Resume122.md) | [SLAB](TOPICS.md#slab) |
| 123 | [四源消元和固定超额阶极点](../Resume123.md) | [COLLECT](TOPICS.md#collect) · [SLAB](TOPICS.md#slab) · [POLES](TOPICS.md#poles) |
| 124 | [移动谱支和高重极点](../Resume124.md) | [COLLECT](TOPICS.md#collect) · [SLAB](TOPICS.md#slab) · [POLES](TOPICS.md#poles) |
| 125 | [链复形和有限群 Fourier 对偶](../Resume125.md) | [MOD](TOPICS.md#mod) |
| 126 | [星管主根与棋盘拼接](../Resume126.md) | [WHEEL](TOPICS.md#wheel) · [DECIMATE](TOPICS.md#decimate) |
| 127 | [任意尺寸棋盘拼接](../Resume127.md) | [DECIMATE](TOPICS.md#decimate) |
| 128 | [棋盘残量的复核与正性](../Resume128.md) | [DECIMATE](TOPICS.md#decimate) |
| 129 | [正权双副本递推](../Resume129.md) | [DECIMATE](TOPICS.md#decimate) |
| 130 | [低温收敛、逐阶定位和代数限制](../Resume130.md) | [LOW](TOPICS.md#low) |
| 131 | [低温折线和最近邻系数](../Resume131.md) | [LOW](TOPICS.md#low) |
| 132 | [低温分叉与闭环](../Resume132.md) | [LOW](TOPICS.md#low) |
| 133 | [开放截面端口矩阵和线性记忆](../Resume133.md) | [POLES](TOPICS.md#poles) · [CIRCUIT](TOPICS.md#circuit) · [MODFOUR](TOPICS.md#modfour) |
| 134 | [轴互换与面间长返回](../Resume134.md) | [SLAB](TOPICS.md#slab) · [POLES](TOPICS.md#poles) |
| 135 | [各向同性幂级数的模幂检验](../Resume135.md) | [MOD](TOPICS.md#mod) · [POLES](TOPICS.md#poles) · [LITERATURE](TOPICS.md#literature) · [STACKS](TOPICS.md#stacks) · [CUBICDIM](TOPICS.md#cubicdim) · [RETURN16](TOPICS.md#return16) · [CUMTRUNC](TOPICS.md#cumtrunc) |
| 136 | [层间传播与两个四键界面](../Resume136.md) | [COLLECT](TOPICS.md#collect) · [POLES](TOPICS.md#poles) · [LITERATURE](TOPICS.md#literature) · [LOCALMOD](TOPICS.md#localmod) · [SATJET](TOPICS.md#satjet) · [RETURN16](TOPICS.md#return16) |
| 137 | [相邻四键界面的接触](../Resume137.md) | [COLLECT](TOPICS.md#collect) · [POLES](TOPICS.md#poles) |
| 138 | [柱长、最低横向阶和完美匹配](../Resume138.md) | [COLLECT](TOPICS.md#collect) · [POLES](TOPICS.md#poles) |
| 139 | [接缝占用和面内四次项](../Resume139.md) | [COLLECT](TOPICS.md#collect) · [POLES](TOPICS.md#poles) |
| 140 | [六、八阶留数的端面计数](../Resume140.md) | [COLLECT](TOPICS.md#collect) · [POLES](TOPICS.md#poles) |
| 141 | [复极点按横边分解](../Resume141.md) | [COLLECT](TOPICS.md#collect) · [POLES](TOPICS.md#poles) |
| 142 | [三臂星对称和高阶极点](../Resume142.md) | [COLLECT](TOPICS.md#collect) · [POLES](TOPICS.md#poles) |
| 143 | [分叉树的连通贡献](../Resume143.md) | [COLLECT](TOPICS.md#collect) · [POLES](TOPICS.md#poles) · [CUBICDIM](TOPICS.md#cubicdim) |
| 144 | [平面切割和条带端口](../Resume144.md) | [COLLECT](TOPICS.md#collect) · [PF](TOPICS.md#pf) |
| 145 | [分叉端口的四点配对](../Resume145.md) | [COLLECT](TOPICS.md#collect) · [PF](TOPICS.md#pf) |
| 146 | [四点修正与两线缩放](../Resume146.md) | [COLLECT](TOPICS.md#collect) · [PF](TOPICS.md#pf) · [DIST](TOPICS.md#dist) |
| 147 | [键协方差的距离递推与谱](../Resume147.md) | [COLLECT](TOPICS.md#collect) · [DIAGONAL](TOPICS.md#diagonal) · [DIST](TOPICS.md#dist) |
| 148 | [反向传递和距离微分超越](../Resume148.md) | [COLLECT](TOPICS.md#collect) · [DIST](TOPICS.md#dist) · [RIM](TOPICS.md#rim) · [CUBICDIM](TOPICS.md#cubicdim) |
| 149 | [固定管的连通正和与反向路径](../Resume149.md) | [DIST](TOPICS.md#dist) · [RECON](TOPICS.md#recon) |
| 150 | [首次回返与主根误差](../Resume150.md) | [BOUNDS](TOPICS.md#bounds) · [RECON](TOPICS.md#recon) · [RETURN](TOPICS.md#return) |
| 151 | [前缀命中的指数尾](../Resume151.md) | [BOUNDS](TOPICS.md#bounds) · [RECON](TOPICS.md#recon) · [RETURN](TOPICS.md#return) |
| 152 | [消元后主根夹界](../Resume152.md) | [BOUNDS](TOPICS.md#bounds) · [RECON](TOPICS.md#recon) · [COVORDER](TOPICS.md#covorder) |
| 153 | [辅助孤立点和多层分布重建](../Resume153.md) | [RECON](TOPICS.md#recon) |
| 154 | [自由初态的行配置下界](../Resume154.md) | [RECON](TOPICS.md#recon) · [ALLORDERS](TOPICS.md#allorders) |
| 155 | [重建主向量需要的观测数](../Resume155.md) | [RECON](TOPICS.md#recon) |
| 156 | [角传递与中心行](../Resume156.md) | [CORNER](TOPICS.md#corner) |
| 157 | [从正反传递恢复角权](../Resume157.md) | [CORNER](TOPICS.md#corner) |
| 158 | [守恒块和主态](../Resume158.md) | [WIDTH](TOPICS.md#width) · [CORNER](TOPICS.md#corner) |
| 159 | [双行非负递推和第三行](../Resume159.md) | [CORNER](TOPICS.md#corner) · [ALLORDERS](TOPICS.md#allorders) |
| 160 | [长方体的格雷码消元](../Resume160.md) | [DECIMATE](TOPICS.md#decimate) · [CORNER](TOPICS.md#corner) · [HALF](TOPICS.md#half) |
| 161 | [去除点场与圈空间递推](../Resume161.md) | [DECIMATE](TOPICS.md#decimate) · [HALF](TOPICS.md#half) |
| 162 | [局部可行和真实贡献](../Resume162.md) | [DECIMATE](TOPICS.md#decimate) · [HALF](TOPICS.md#half) |
| 163 | [同层正贡献分支数](../Resume163.md) | [DECIMATE](TOPICS.md#decimate) · [HALF](TOPICS.md#half) |
| 164 | [跨层计数和局部权合并](../Resume164.md) | [DECIMATE](TOPICS.md#decimate) · [HALF](TOPICS.md#half) |
| 165 | [周期格逐块选轴与配对](../Resume165.md) | [DECIMATE](TOPICS.md#decimate) · [HALF](TOPICS.md#half) · [PORTBITS](TOPICS.md#portbits) |
| 166 | [三面标志及特征标消项](../Resume166.md) | [DECIMATE](TOPICS.md#decimate) · [HALF](TOPICS.md#half) |
| 167 | [双重求和与正列权](../Resume167.md) | [DECIMATE](TOPICS.md#decimate) · [HALF](TOPICS.md#half) |
| 168 | [固定标志的六平面传递](../Resume168.md) | [DECIMATE](TOPICS.md#decimate) · [HALF](TOPICS.md#half) |
| 169 | [耦合的两个半边长模型](../Resume169.md) | [RG](TOPICS.md#rg) · [DECIMATE](TOPICS.md#decimate) · [HALF](TOPICS.md#half) · [CIRCUIT](TOPICS.md#circuit) · [GHOST](TOPICS.md#ghost) |
| 170 | [粗格重建和一维可解子族](../Resume170.md) | [RG](TOPICS.md#rg) · [DECIMATE](TOPICS.md#decimate) · [HALF](TOPICS.md#half) |
| 171 | [混合模式与可对角化截面](../Resume171.md) | [RG](TOPICS.md#rg) · [CORNER](TOPICS.md#corner) |
| 172 | [主态偶模式不可直接删除](../Resume172.md) | [RG](TOPICS.md#rg) · [CORNER](TOPICS.md#corner) |
| 173 | [主向量偶模式的下界](../Resume173.md) | [RG](TOPICS.md#rg) · [CORNER](TOPICS.md#corner) |
| 174 | [距离按余数分组](../Resume174.md) | [RG](TOPICS.md#rg) · [DIST](TOPICS.md#dist) · [TEMP](TOPICS.md#temp) · [HALF](TOPICS.md#half) · [SUBSEQ](TOPICS.md#subseq) |
| 175 | [缩半的奇偶横键](../Resume175.md) | [RG](TOPICS.md#rg) · [DIST](TOPICS.md#dist) · [TEMP](TOPICS.md#temp) · [HALF](TOPICS.md#half) · [SUBSEQ](TOPICS.md#subseq) |
| 176 | [整条等距子列和最近邻恢复](../Resume176.md) | [RG](TOPICS.md#rg) · [DIST](TOPICS.md#dist) · [TEMP](TOPICS.md#temp) · [HALF](TOPICS.md#half) · [SUBSEQ](TOPICS.md#subseq) |
| 177 | [单温度常数倍缩放的条件限制](../Resume177.md) | [RG](TOPICS.md#rg) · [DIST](TOPICS.md#dist) · [TEMP](TOPICS.md#temp) · [HALF](TOPICS.md#half) · [SUBSEQ](TOPICS.md#subseq) |
| 178 | [距离微分关系和温度变换](../Resume178.md) | [RG](TOPICS.md#rg) · [DIST](TOPICS.md#dist) · [TEMP](TOPICS.md#temp) · [HALF](TOPICS.md#half) · [SUBSEQ](TOPICS.md#subseq) |
| 179 | [多温度限制与有符号链](../Resume179.md) | [RG](TOPICS.md#rg) · [DIST](TOPICS.md#dist) · [TEMP](TOPICS.md#temp) · [HALF](TOPICS.md#half) · [SUBSEQ](TOPICS.md#subseq) |
| 180 | [格边生成的温度变换和十四态](../Resume180.md) | [CAUSAL](TOPICS.md#causal) · [HALF](TOPICS.md#half) · [SUBSEQ](TOPICS.md#subseq) · [SHELL](TOPICS.md#shell) |
| 181 | [首个绕行与双圈共弦](../Resume181.md) | [CAUSAL](TOPICS.md#causal) · [SHELL](TOPICS.md#shell) |
| 182 | [空穿越消项与分母更正](../Resume182.md) | [CAUSAL](TOPICS.md#causal) · [SHELL](TOPICS.md#shell) |
| 183 | [真实插点的层号递推障碍](../Resume183.md) | [CAUSAL](TOPICS.md#causal) · [SHELL](TOPICS.md#shell) · [DIM](TOPICS.md#dim) |
| 184 | [一次退步抵消和二次换元](../Resume184.md) | [CAUSAL](TOPICS.md#causal) · [SHELL](TOPICS.md#shell) · [CONTACTALL](TOPICS.md#contactall) |
| 185 | [四条额外格边和三次换元](../Resume185.md) | [CAUSAL](TOPICS.md#causal) · [SUBSEQ](TOPICS.md#subseq) · [SHELL](TOPICS.md#shell) |
| 186 | [超越距离权重的温度微分超越](../Resume186.md) | [BASIC](TOPICS.md#basic) · [DIAGONAL](TOPICS.md#diagonal) · [DIST](TOPICS.md#dist) · [TEMP](TOPICS.md#temp) · [SUBSEQ](TOPICS.md#subseq) · [RIM](TOPICS.md#rim) · [STACKS](TOPICS.md#stacks) · [JOINT](TOPICS.md#joint) |
| 187 | [谱逆矩、替代正谱和零距离恢复](../Resume187.md) | [DIST](TOPICS.md#dist) · [TEMP](TOPICS.md#temp) · [FOUR](TOPICS.md#four) |
| 188 | [四点带 776 和任意距离修正](../Resume188.md) | [TEMP](TOPICS.md#temp) · [FOUR](TOPICS.md#four) |
| 189 | [四点带下一阶与二维缺陷核](../Resume189.md) | [WIND](TOPICS.md#wind) · [SLAB](TOPICS.md#slab) · [PF](TOPICS.md#pf) · [FOUR](TOPICS.md#four) · [DIM](TOPICS.md#dim) · [MODFOUR](TOPICS.md#modfour) |
| 190 | [任意维求和后回三维](../Resume190.md) | [SHELL](TOPICS.md#shell) · [DIM](TOPICS.md#dim) · [ZEROLOCAL](TOPICS.md#zerolocal) |
| 191 | [两条同终点行走和修正](../Resume191.md) | [SHELL](TOPICS.md#shell) · [DIM](TOPICS.md#dim) |
| 192 | [任意维外场展开与零场](../Resume192.md) | [DIM](TOPICS.md#dim) · [ZEROLOCAL](TOPICS.md#zerolocal) · [HARDLOCK](TOPICS.md#hardlock) · [FEJER](TOPICS.md#fejer) · [CHANGE](TOPICS.md#change) · [PINUNIFORM](TOPICS.md#pinuniform) · [ZEROCERT](TOPICS.md#zerocert) |
| 193 | [算术张量、复温点与八阶](../Resume193.md) | [ARITH](TOPICS.md#arith) · [MOD](TOPICS.md#mod) · [DIM](TOPICS.md#dim) · [SPARSETRACE](TOPICS.md#sparsetrace) |
| 194 | [数字递推、选根限制和三路总数](../Resume194.md) | [WIND](TOPICS.md#wind) · [INVERSE](TOPICS.md#inverse) · [CONTACT](TOPICS.md#contact) · [DIAGONAL](TOPICS.md#diagonal) · [ARITH](TOPICS.md#arith) · [BESSEL](TOPICS.md#bessel) · [TEMP](TOPICS.md#temp) · [CIRCUIT](TOPICS.md#circuit) · [JOINT](TOPICS.md#joint) |
| 195 | [首项消去与投影的形式化](../proof195/Euler.md) | [DIAGONAL](TOPICS.md#diagonal) |
| 196 | [零场的普通求和](../proof196/Sech.md) | [ZEROLOCAL](TOPICS.md#zerolocal) · [POSITIVITY](TOPICS.md#positivity) · [FEJER](TOPICS.md#fejer) · [CHANGE](TOPICS.md#change) · [CONTACTALL](TOPICS.md#contactall) · [SPARSETRACE](TOPICS.md#sparsetrace) · [PINUNIFORM](TOPICS.md#pinuniform) · [ALLORDERS](TOPICS.md#allorders) |
| 197 | [对数换元与绝对尾](../proof197/Log.md) | [ZEROLOCAL](TOPICS.md#zerolocal) · [CHANGE](TOPICS.md#change) |
| 198 | [删键比较和原图增益界](../proof198/Lock.md) | [HARDLOCK](TOPICS.md#hardlock) · [QUENCHED](TOPICS.md#quenched) · [FIELDCOST](TOPICS.md#fieldcost) · [ZEROCERT](TOPICS.md#zerocert) · [MASSBOUND](TOPICS.md#massbound) · [TORUSCAP](TOPICS.md#toruscap) |
| 199 | [留数判据的反例和链](../proof199/Moments.md) | [POSITIVITY](TOPICS.md#positivity) |
| 200 | [相关端点的梯形末端](../proof200/Rails.md) | [POSITIVITY](TOPICS.md#positivity) · [REALPINS](TOPICS.md#realpins) |
| 201 | [左侧温度模与局部律](../proof201/Modulus.md) | [LOCALMOD](TOPICS.md#localmod) · [FEJER](TOPICS.md#fejer) · [QUENCHED](TOPICS.md#quenched) · [CHANGE](TOPICS.md#change) · [ALLORDERS](TOPICS.md#allorders) · [SQUEEZE](TOPICS.md#squeeze) · [FIELDCOST](TOPICS.md#fieldcost) · [MASSBOUND](TOPICS.md#massbound) |
| 202 | [高场换权和最近邻精度](../proof202/Fejer.md) | [FEJER](TOPICS.md#fejer) · [QUENCHED](TOPICS.md#quenched) · [CHANGE](TOPICS.md#change) · [SPARSETRACE](TOPICS.md#sparsetrace) · [ABELLIMIT](TOPICS.md#abellimit) |
| 203 | [重叠平移图案与局部自旋公式](../proof203/Quenched.md) | [HARDLOCK](TOPICS.md#hardlock) · [QUENCHED](TOPICS.md#quenched) · [CHANGE](TOPICS.md#change) · [SPARSETRACE](TOPICS.md#sparsetrace) · [ALLORDERS](TOPICS.md#allorders) |
| 204 | [低温近方形整段与混合微分关系](../proof204/Rim.md) | [RIM](TOPICS.md#rim) · [STACKS](TOPICS.md#stacks) |
| 205 | [固定纵向代数参数与多层余项](../proof205/Stacks.md) | [STACKS](TOPICS.md#stacks) |
| 206 | [等耦合高温模二导数空间的三次增长](../proof206/Cubic.md) | [CUBICDIM](TOPICS.md#cubicdim) · [JOINT](TOPICS.md#joint) · [SATJET](TOPICS.md#satjet) · [GHOST](TOPICS.md#ghost) |
| 207 | [配分函数二阶障碍与五个热力学量的联合独立](../proof207/Joint.md) | [JOINT](TOPICS.md#joint) · [SATJET](TOPICS.md#satjet) |
| 208 | [等耦合能量的二进高位与有限扩张判据](../proof208/Saturation.md) | [SATJET](TOPICS.md#satjet) · [RETURN16](TOPICS.md#return16) · [CONTACTALL](TOPICS.md#contactall) |
| 209 | [等耦合能量模16、偏轴交叉返回与四次域](../proof209/Return.md) | [RETURN16](TOPICS.md#return16) · [CONTACTALL](TOPICS.md#contactall) · [GHOST](TOPICS.md#ghost) |
| 210 | [任意有限源的局部方差与温度有理常数项展开](../proof210/Contact.md) | [CONTACTALL](TOPICS.md#contactall) · [GHOST](TOPICS.md#ghost) · [MODFOUR](TOPICS.md#modfour) · [CUMTRUNC](TOPICS.md#cumtrunc) |
| 211 | [单核温度子列升位与完整首位的逆向恢复](../proof211/Ghost.md) | [GHOST](TOPICS.md#ghost) · [MODFOUR](TOPICS.md#modfour) |
| 212 | [单圈降维，三维配分函数的模四公式和能量递增精度](../proof212/Plane.md) | [MODFOUR](TOPICS.md#modfour) |
| 213 | [算术张量局部值与三维稀疏切面的次指数生成](../proof213/Sparse.md) | [SPARSETRACE](TOPICS.md#sparsetrace) · [ABELLIMIT](TOPICS.md#abellimit) · [ZEROCERT](TOPICS.md#zerocert) |
| 214 | [从稳定场系数提取自发磁化并消去零场压强一阶误差](../proof214/Boundary.md) | [ABELLIMIT](TOPICS.md#abellimit) · [PINUNIFORM](TOPICS.md#pinuniform) · [ALLORDERS](TOPICS.md#allorders) · [ZEROCERT](TOPICS.md#zerocert) |
| 215 | [任意正钉点的一致单点磁化、异号区的精确消项和首个转弯反馈](../proof215/Pinned.md) | [PINUNIFORM](TOPICS.md#pinuniform) · [ALLORDERS](TOPICS.md#allorders) · [SQUEEZE](TOPICS.md#squeeze) · [COVORDER](TOPICS.md#covorder) · [ZEROCERT](TOPICS.md#zerocert) |
| 216 | [全温正相任意点数的一致求值与高阶自旋乘积的锐几何项](../proof216/Orders.md) | [ALLORDERS](TOPICS.md#allorders) · [SQUEEZE](TOPICS.md#squeeze) |
| 217 | [全温正相有理级数的有效选阶与自由盒磁化下界](../proof217/Squeeze.md) | [SQUEEZE](TOPICS.md#squeeze) · [FIELDCOST](TOPICS.md#fieldcost) · [ZEROCERT](TOPICS.md#zerocert) · [MASSBOUND](TOPICS.md#massbound) |
| 218 | [任意插键的普通累积量整除与模幂接缝闭合](../proof218/Cumulant.md) | [CUMTRUNC](TOPICS.md#cumtrunc) · [PORTBITS](TOPICS.md#portbits) |
| 219 | [同温三维边子图的端口容量与无源续接判别](../proof219/Ports.md) | [PORTBITS](TOPICS.md#portbits) · [PINCLOUD](TOPICS.md#pincloud) · [REALPINS](TOPICS.md#realpins) |
| 220 | [完整均匀立方格上实际条件矩的解析唯一性](../proof220/Conditional.md) | [PINCLOUD](TOPICS.md#pincloud) · [REALPINS](TOPICS.md#realpins) · [RAYPAIR](TOPICS.md#raypair) |
| 221 | [完整晶格条件矩闭包的全维内点与精度代价](../proof221/Interior.md) | [REALPINS](TOPICS.md#realpins) · [RAYPAIR](TOPICS.md#raypair) |
| 222 | [两条直链覆盖全部五档端点之间的空隙](../proof222/Rays.md) | [RAYPAIR](TOPICS.md#raypair) |
| 223 | [任意实向量下的外场协方差矩阵序](../proof223/Field.md) | [COVORDER](TOPICS.md#covorder) · [FIELDCOST](TOPICS.md#fieldcost) · [MASSBOUND](TOPICS.md#massbound) · [TORUSCAP](TOPICS.md#toruscap) |
| 224 | [撤场的平方距离与磁化的全温积分幂律](../proof224/Bridge.md) | [FIELDCOST](TOPICS.md#fieldcost) · [ZEROCERT](TOPICS.md#zerocert) · [MASSBOUND](TOPICS.md#massbound) |
| 225 | [高场单表的全温定阶证书、条件磁化与绝对尾](../proof225/Certificate.md) | [ZEROCERT](TOPICS.md#zerocert) · [MASSBOUND](TOPICS.md#massbound) |
| 226 | [三维周期格的有质量红外界与撤场系数 5](../proof226/Capacity.md) | [MASSBOUND](TOPICS.md#massbound) · [TORUSCAP](TOPICS.md#toruscap) |
| 227 | [三维偶周期格的实际删键与低频方差](../proof227/Bound.md) | [TORUSCAP](TOPICS.md#toruscap) |
