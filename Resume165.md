# 第 165 轮　任意逐块分面下的真实周期格与两套配对递推

目标仍是三维简单立方零场、均匀最近邻 Ising 模型的解析解。接续第 164 轮的 [局部多项式和路径数](Resume164.md)。本轮已修正 [Axis165Face](Axis165Face.lean) 并完成统一复验。

## 主定理及边界

设三轴粗坐标集为 $I,J,H$，各有一个置换，细坐标另附一位 $\epsilon_i\in\{0,1\}$。沿某轴走正一步，0 位变 1 位，1 位变 0 位且粗坐标前进一次。粗坐标取长度 $m,n,p$ 的周期置换时，这给出 $2m\times2n\times2p$ 三维周期格。每个长度至少 4 时每条无向最近邻键只计一次，长度 2 时按两条平行键计。每个全偶或全奇基点各放一个单位立方。给每个立方 $b$ 任意指定一根轴，按该轴把相对面角点依次记成 $0,1,2,3$ 和 $7,6,5,4$。$L_b$ 表示这八个位置在真实格点的编号。$N=8mnp$。

[Grid165.shared](Gate165Shared.lean) 证明任意实 $K$、$t=\tanh K$ 的恒等式
$$
 Z(K)=2^N(\cosh K)^{3N}\sum_{z:V\to\{0,1\}}\ \prod_b H_t(z\circ L_b).
$$
令 $P_0,P_1$ 为两面的选中位数奇偶。若二者不同，$H_t=0$。否则 $H_t=G_{(-1)^{P_0}}$。两个 $G_s$ 各自满足 [Wick 配对递推](Gate165Wick.lean)，分别由空端口权重和 28 个二端口权重生成。空端口规范化在有限实温参上始终可用，见 [Vacuum165](Vacuum165.md)。[Vacuum165Star](Vacuum165Star.md) 说明有理线性秩和附加证据。任一扩张只在选对奇偶后复原真实权重，不能把整个三维和直接替换为一张自由费米子行列式。

## 证明索引

1. [Gate165Sign](Gate165Sign.lean)、[Gate165Cross](Gate165Cross.lean)、[Gate165Ends](Gate165Ends.lean) 处理开区间或闭区间符号，在两个端点间抵消交叉项。[Gate165Stable.preserve](Gate165Stable.lean) 证明任意有序有限端口上的匹配门恒等式保持。[Gate165Plain](Gate165Plain.lean) 处理嵌套纵键和相邻键。[Gate165Cube](Gate165Cube.lean) 加入 4 根纵键、6 根面内键及最后 2 根截缝键，证明两种扩张和扇区选择。
2. [Gate165Walsh](Gate165Walsh.lean)、[Gate165Physical](Gate165Physical.lean) 证明单键、十二键玻尔兹曼权重与端口系数间的双向关系。[Gate165Network.network](Gate165Network.lean) 以正交求和处理任意拼接。
3. [Gate165Grid.origins](Gate165Grid.lean) 逐轴证明真实格边有唯一归属。[Gate165Cover](Gate165Cover.lean) 核对三个方向的边权和坐标。[Gate165Torus](Gate165Torus.lean) 对任意逐块方向完成总和与规范因子核对。[Gate165Frame](Gate165Frame.lean)、[Gate165Interface](Gate165Interface.lean) 给出每种基点颜色与原顶点之间的双射，两份端口位必须逐顶点相同。[Gate165Shared](Gate165Shared.lean) 据此只保留每顶点一个二值变量。
4. [Axis165](Axis165.md) 研究最优分面与 16 维管传递，三种算法在 $4\times4\times2$ 逐整数吻合。[Transport165](Transport165.md) 和 [交替轴](Transport165Axis.md) 给出预选符号的振幅障碍、傅里叶消项和对应的证明范围。数值重放与纸笔桥接不混入 Lean 证书。

统一重放 Lean 4.8.0。本轮 31 个目标、含依赖 80 份本地源码，295 份公理输出，零警告，无 native_decide。python Replay165.py、python Audit165.py。此结果是有限体积的精确局部消元，仍须对 $z$ 求和，尚未找到全局解析闭式或一般不存在性证明。下一轮同时保留每个立方的三方向面奇偶，研究这些标志与平面自由度的耦合。

---

[上一轮](Resume164.md) · [复验说明](docs/2026-12-12.md) · [Lean 清单](Checked165.json) · [验证日志](Verified165.log) · [下一轮](Resume166.md)
