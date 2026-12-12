# 第159轮　双行精确非负递推与第三行的变化

接续[第 158 轮](Resume158.md)。目标为三维最近邻零场均匀 Ising 模型的解析解，$t=\tanh K$。

[双行守恒块](Resume158.md) 中令 $B_n$ 为未归一 Bell 变换，$\widehat M=2^{-n} B_n^\top M B_n$。每个位置的两个符号为 $s_i,r_i$，$p_i=-s_i r_i$，物理两自旋积为 $a_i=s_i\prod_{j>i}p_j$。从另一端看，只需传递一个符号，见 [Flip159](Flip159.md)。

* 两层之间非平凡的二态块允许交换 $s_i,r_i$，相等时权重 $t$，不同则保持权重 $(1+t^2)/2$、互换权重 $(1-t^2)/2$。[vertical_rep](Corner159Vertical.lean) 验证全轴。
* 横键权重 $\prod_i(1+t a_i)$ 在 Bell 坐标中为对角。射线上的其他边则在互不相交的相邻对上交换，含中心的首位有一个已知符号。[wire_rep](Corner159Charge.lean) 及 [Flip159Keep](Flip159Keep.lean) 验证。
* 令 $C_n$ 为无末态方格角权。剥首行后，按首行字母 $a$ 的子块为 $D(a)W_a C_n W_a$。变换到新坐标后，$a$ 与全反号 $\bar a$ 的贡献之比为左右字的总奇偶性乘积。奇偶相异相消，相同相加，故只留 $a$ 第一自旋为正的代表。[reduce](Corner159Cancel.lean) 验证此消项，[positive_model](Corner159Positive.lean) 给出任意 $n$、$K>0$ 的纯非负递推，与真实角矩阵换基后严格相等。中心第一自旋为负的情况由同时反号得到。该表示仍随半径增长。

三行的近似对称性与条件上界见 [Bridge159](Bridge159.md)，低次数对易子搜索见 [Bridge159Search](Bridge159Search.md)。手推的消息树映射、渐近率与精确有限域程序各有验证范围。任意宽度的负场删行和谱矩读数见 [Words159](Words159.md)，[Words159Bound](Words159Bound.lean) 的证书依赖具体谱假设。

本轮 22 个目标、128 个含依赖源码、470 份公理输出，零警告，无 native_decide。python Replay159.py 和 python Audit159.py 可复核。下一轮转任意宽度的镜像折合、低维格点重新编号与热参量递推。

---

[上一轮](Resume158.md) · [复验说明](docs/2026-12-12.md) · [Lean 清单](Checked159.json) · [验证日志](Verified159.log) · [下一轮](Resume160.md)
