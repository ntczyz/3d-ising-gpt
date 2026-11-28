# 第 132 轮接续记录

原问题仍是零场、最近邻、各向同性的三维简单立方格 Ising 模型解析解。本轮从第 131 轮折线的剩余支集进入分叉与闭环，另从所有自旋的局部二项分解研究同一模型。K=βJ，w=exp(−2K)。

## 已验证的恒等式

* BranchAlgebra132 及 BranchBulk132 将固定三个正坐标方向、三个臂长独立变化的所有直三脚架在任意低温阶的不可约权重求和，作为真实 3(1−C) 的一个精确部分。形式参数 d 满足 w⁴d²+(1−w⁴)d−w²=0、d(0)=0。八角配分比为 (1+d³)(1+dw⁴)³/[(1+d²w²)³(1+w⁶)]。全阶能量经 2w 对数导数得到且可消去导数。TreeRealRatio132.corner_limit 独立将有限三臂配分比在整个实区间 0<w≤1 接至相同的正实根。三臂各沿一个固定方向，其他嵌入、复杂树和网格环仍会贡献。
* TreeGluing132、TreeMessage132、TreeTripod132 证明真实单键拼接的两态更新与三正交臂的全臂长公式。CycleTrace132、CycleLattice132、CycleRectangle132 把真实无弦环降到两个特征根的幂和。CycleSigns132 在有固定外邻的真实方格上给出同为偶数个异号键却有不同配分和的精确反例。
* BondCover132.partition 对任意有限正边界三维形状及任意交换环给出纯边子集配分公式，保留 w=0、复数及形式变量。CoveredSources132.transform 针对一般有限自由图与任意自旋乘积源，CoveredSources132.infinite_volume 返回所有 K≥0 的无限体自由态两点函数的盒极限。这个表示还要计算体积极限。
* 在自由图上，设 A 是选中的键，J 是待测顶点集，u(J) 是 J 中无顶点被 A 接触的概率，d_x 是原图度数。CoverEvents132.one、two 验证 u({x})=(1+w^{d_x})/2，u({x,y})=(1+w^{d_x})(1+w^{d_y})(1+〈σ_xσ_y〉)/4（x≠y）。CoverDuality132.duality 对所有被指定的键集 B 证明 Pr(B⊆A)=(1−w²)^|B| u(V(B))/∏_{x∈V(B)}(1+w^{d_x})。CoverRecurrence132.linear 通过容斥给出只含 u 的有限线性方程，右边遍历与 J 接触的边集的子集。这些式子不假定树形几何或相邻键独立。
* 上述两个版本的边集公式分别采用固定正外壳和自由边界。二进制变量在不同历史文件中命名不同，实际 Gibbs 接口以 GraphSources105.gibbs 的 Incident102.sign 为准。有限体的边集概率解释取 0≤w≤1。
* CoverChain132、CoverUpdate132、CoverMix132 已证明有限体唯一性。对任意有限图及 0<w<1，归一化加上所有指定边集 B 的包含/空点事件等式唯一确定整个边集分布，亦唯一确定每一个源的自旋矩。证明使用有详细平衡的有限 Markov 链及下界 (w²)^|E| 的一步回空概率。从任意初始概率律作 n 步，ℓ¹ 误差至多乘 (1−w^{2|E|})^n。此估计依赖体积。归一化线性系统已比普通有限体重写多出唯一性，但尚未给出临界点的体积一致收敛。
* TreeDerivative132.energy_limit 把所有正臂长按立方截断所得的实温能量极限接到三臂代数式的对数导数，对 0<w<1 成立。BranchCancellation132.exchange 证明八角比的分子减分母恰为三条端口差之积再乘 (1−六端口乘积)。CycleReturn132.physical_error 给出把开放链两端误当独立时损失的确切闭缝项 [w⁴(1−w²)]ⁿ/Q_n²。
* BranchReal132.physical 已将八种取向全部接回真实三维相关函数，0<w≤1/140 上的余项绝对收敛。8 个三脚架族与上一轮正向折线严格不交，合计的 18 阶首项为 288（按 3(1−C) 的归一化）。
* CubicClosure132 和 CubicBracket132 给出无限三维格本身的无自旋递推。令 V(B) 为边集 B 的端点，N(B) 为所有触及 V(B) 的边，p=1−w²。u₀(B)=1[B=∅]，uₙ₊₁(B)=p^|B|/(1+w⁶)^|V(B)| · Σ_{T⊆N(B)} (−1)^|T|uₙ(T)。任一 n 仅使用距离端点至多 n 层的真实格边。Cₙ=4uₙ({e})/p−1 满足 C₂ₙ ≤ C(K) ≤ C₂ₙ₊₁，上下界单调内缩，对所有有限 K>0 成立。令 α=11(1−w²)/(1+w⁶)²，则 |Cₙ−C(K)|≤4αⁿ/p。在 α<1（约 K<0.05739823）的严格高温区，Cₙ→C(K)；在 w≤2/3 时 Lean 验证 α>5。Ferrenberg、Xu、Landau 的 [独立临界点模拟](https://arxiv.org/abs/1806.03558) 给 Kc≈0.221654626，此时 α≈5.6494。此界不能证明临界点上下序列的极限相同。
* RingCount132.rings_iff 按长度枚举所有真实平移规范化的无弦环。CycleSector132.split 把它们从前两族剩余目录中分离。CycleSum132.tail 给全铁磁区间的环连通对数尾界 54(J+11)(8/9)^J，这一结果仅计这些环。环配分的真实 Möbius 对数已由 CycleLogCluster132.actual 证明。

## 验证和下一步

入口 `python Replay131.py --round 132 --jobs 1`。下一步检查边集线性方程在有限体中的唯一性、误差控制的体积依赖，并将归一化三臂闭式和原折线分解合并。数值已知的临界指数未用作前提。文献背景可参见 [Andrén 与 Markström 的图 Ising 多项式原文](https://www.sciencedirect.com/science/article/pii/S0166218X09000821)；本轮恒等式均由自旋求和或格边定义在 Lean 中推导。
