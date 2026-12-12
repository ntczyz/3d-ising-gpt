# 第 160 轮　从反向传递到任意长方体的逐位消元

目标仍是三维简单立方格均匀零场 Ising 的解析解。上一轮讨论了[双行守恒块](Resume159.md)。

## 从物理权重到递推

设自由边界长方体为 $B=[a]\times[b]\times[c]$。每条正坐标方向的最近邻键仅取一次，
$$Z_B(K)=\sum_{\sigma\in\{\pm1\}^B}\prod_{uv\in E_+(B)}\exp(K\sigma_u\sigma_v).$$
任取 $a\le2^p,b\le2^q,c\le2^r$，令 $d=p+q+r$。三轴分段格雷码将顶点注入 $d$ 位超立方体，每条真实边只差一位。[Bridge160Box](Bridge160Box.lean) 验证编码。[Corner160Pad](Corner160Pad.lean) 将位段编号接为 Fin d，核对翻转哪一位和补点自由自旋求和。[Corner160Box](Corner160Box.lean) 的 slot_inj、mask、all_boxes 逐条核对真实边和总权重。对任意实 $K$，
$$\mathrm{solve}(d,P_K)=2^{2^d-abc} Z_B(K).$$
这里 $P_K$ 对每条真实有向边赋 $(\cosh K,\sinh K)$，其他槽赋 $(1,0)$，包括反向冗余槽、未使用顶点上的键和所有初态点场。没有把超立方体的其他边误计进三维模型。$K=0$ 时回到 $Z_B=2^{abc}$。数学上可逐轴只取够用的位数。

## 反向合并的精确算式

每个槽存 $p=(p_0,p_1)$，读作 $p_0+p_1\chi$，其中 $\chi=x_i$ 或 $x_ix_j$。按首位把两半的自旋写成 $x_i,y_i=x_i a_i$。同一槽的两侧参数 $p,q$ 允许不同。按 $\chi(x)$ 的常数项和一次项分开，得到子问题的两个候选系数对
$$U_0=(p_0q_0,p_1q_1),\qquad U_1=(p_1q_0,p_0q_1).$$
选 $U_1$ 的槽组成 $S$。跨首位的两向边只读 $a_i$，按 $(u,v)\ast(s,t)=(us+vt,ut+vs)$ 乘进子问题的相应点场。记全部新槽为 $P_S$。由自旋求和正交性，令 $N=2^{d-1}$，
$$\mathrm{solve}(d,P)=2^N \sum_{S:\ \prod_{e\in S}\chi_e\equiv1}\mathrm{solve}(d-1,P_S).$$
$d=0$ 时只有一个顶点，对其两种取值求和。每步都保持单点与双点权的形式，选择集合间仍须求和。[Corner160Pair](Corner160Pair.lean) 证明局部代数与正交投影，[Corner160Cube](Corner160Cube.lean) 证明逐位分拆，[Corner160Step](Corner160Step.lean) 证明重组，[Corner160Iter](Corner160Iter.lean) 的 one 与 exact_all 覆盖任意深度和实权。

## 镜像特例及限制

[Corner160Mirror](Corner160Mirror.lean) 覆盖双键、单壁、固定点和穿面边。等权双键活跃时给 $t(1+a_ia_j)$，$t=\tanh K$，可直接合并连通分量，未选键保留 $1+t^2a_ia_j$。[Words160](Words160.md) 说明如何在合并中保留重数以及不对称双键的幂次规则。[Flip160](Flip160.md) 跟踪整数守恒量在分叉后的遗留部分。

本轮确证的是有限体积的恒等式。每分支保留二体形式不能推出全体分支的和仍是单个二体权，递推深度小也不代表分支总数小。尚未得到任意尺度的固定参数闭合、无限晶格解析解或不存在性证明。

Lean 4.8.0。python Replay160.py 从源文件重放，python Audit160.py 核对记录与源文件摘要。21 个目标，共 79 个本地源码，308 份公理输出，零警告，无额外本地公理、占位证明或 native_decide。下一步消除 S 中全部独立点场选择、分析剩余圈的权重。

---

[上一轮](Resume159.md) · [复验说明](docs/2026-12-12.md) · [Lean 清单](Checked160.json) · [验证日志](Verified160.log) · [下一轮](Resume161.md)
