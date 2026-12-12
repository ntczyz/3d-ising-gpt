# 第 167 轮　两组相同的标志与严格正的列和

接续[第 166 轮](Resume166.md)。目标仍为简单立方三维 Ising 模型解析解。沿用周期格、端口复制 $E$、局部标志 $F$ 与 $C=\ker FE$。每个块的标志为总奇偶和三个面奇偶，后三位对应角 $j$。把所有物理顶点配置能够产生的标志记为 $\mathcal W=\operatorname{im} FE$。

## 公式

设 $l,r\in\mathcal W$。任取 $FEz=l$，局部代表 $R(r_b)$ 见第 166 轮。写 $r_b=(s,j)$。每方向 $i$ 对应一个数字 $h_i$。若 $s=1$ 则数字为 2。若 $s=0$ 且角为原点或第 $i$ 方向的单位向量，数字为 4。其余为 0。$l_b$ 的总奇偶为奇时 $W_K(l_b,r_b)=0$，否则
$$W_K(l_b,r_b)=\prod_i\begin{cases}\cosh(h_i K)&l_{bi}=0,\\\sinh(h_i K)&l_{bi}=1.\end{cases}$$
保留全部实数温参，
$$Z(K)=|C|\sum_{l,r\in\mathcal W} V_K(l,r),\qquad
V_K(l,r)=(-1)^{\sum_b E_bz\cdot R(r_b)}\prod_b W_K(l_b,r_b).$$
两层使用同一集合，归一化因子恰好消完。最有用的恒等式是对每个可行 $r$ 有
$$|C|\sum_l V_K(l,r)=
\sum_{u:\,FEu=r}\exp\!\left(K\sum_{\langle a,b\rangle}\sigma_a(u)\sigma_b(u)\right)>0.$$
右端在 Lean 中以每块 16 个仿射平移分别标号，两个端口副本相合即得到唯一物理自旋。这个式子适用于全有限体积和任意实 $K$，但还须对 $\mathcal W$ 求和。它本身没有消掉体积阶自由度。

## 验证

* [Gate167Test](Gate167Test.lean)、[Gate167Lift](Gate167Lift.lean) 将局部自由平移求和两次，得到存活当且仅当有共享原像。[Gate167Self](Gate167Self.lean)、[Gate167Word](Gate167Word.lean) 证明标志唯一与相位不依赖代表。
* [Hyper167](Hyper167.md) 消去所有外部系数。[Grid167.ising](Gate167Both.lean) 从原始 Z 推到上述双重和。[Gate167Response](Gate167Response.lean)、[Grid167.column 与 real_box](Gate167Column.lean) 将每列化为正的玻尔兹曼和。以上步骤已用 Lean 验证。
* [Local167](Local167.md) 用各轴前缀和、后缀和及零模修正计算可行性与符号。小尺寸 $4\times2\times2$ 按平行双键计，$t=1/3$ 时 18158 个正项与 8652 个负项核对了 8192 个闭合端口的直接求和。[Phase167](Phase167.md) 的两片交错能使 4 个外标志和 4 个内标志相距任意远仍有负号。几何最小性与模态拼接存在书面部分，各报告区分形式验证范围。
* Lean 4.8.0 统一回放 17 个目标、含依赖 48 份本地源码，133 条公理报告，零警告，无 native_decide。python Replay167.py 和 python Audit167.py。日志 SHA256 77e666d7508717c80ba722f403e7fca8f946e83cd83a83da63aa4b0edc184964。

下一步按固定标志的正权列来求和，尝试用六个有方向的平面还原共享自由度，同时研究稀疏斜率与多层四体模型。

---

[上一轮](Resume166.md) · [复验说明](docs/2026-12-12.md) · [Lean 清单](Checked167.json) · [验证日志](Verified167.log) · [下一轮](Resume168.md)
