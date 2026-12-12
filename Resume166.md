# 第 166 轮　三面标志与全格精确消项

目标始终是零场、均匀最近邻简单立方三维 Ising 模型的解析解。沿用[第 165 轮](Resume165.md)的周期格，轴长 $2m,2n,2p$，顶点数 $N=8mnp$，全偶和全奇基点的单位立方共 $g=N/4$ 个。半长为 1 时相应方向按两条平行键计。

## 原模型到新公式

在每个顶点放一个共享端口位 $z_v$。$E_b z$ 表示按立方 $b$ 的 8 个角取出这 8 位。$F$ 记录每个立方的总奇偶和三个正向面的奇偶。$C=\ker FE$。总奇偶必须为 0，其余标志记为 $\delta_b$，每组取一个解 $z_\delta$。以 $t=\tanh K$ 保留任意实温参，令 $r_b=(s,j)$，$s$ 为真时 $R(r_b)$ 只取角 $j$，否则取 $0,j$ 两角的异或。定义
$$
\epsilon(r,z)=(-1)^{\sum_b R(r_b)\cdot E_b z},\qquad
\mathcal R=\{r\mid \epsilon(r,c)=1\ \text{对所有 }c\in C\}.
$$
可把配分函数写为
$$
Z(K)=2^N(\cosh K)^{3N}|C|\!
  \sum_{\delta:(0,\delta)\in\mathrm{im}(FE)}
  \sum_{r\in\mathcal R}\epsilon(r,z_\delta)
  \prod_b\frac{T_t(\delta_b,r_b)}{16}.
$$
其中 $T_t$ 为 [Vacuum166Coeff](Vacuum166Coeff.lean) 的 triple，显式系数见[局部推导](Vacuum166.md)。投影使得保留项的符号与代表解无关。Lean 的 [Grid166.original](Gate166Gluing.lean) 对原始格给出带完整标志和振幅 amplitude 的等式。[Gate166Closed](Gate166Closed.lean) 另证总奇偶为奇时为零、偶时一定可选 d、局部 $16H=\mathrm{formula}$、逐项 amplitude $=T/16$ 与给定合法 d 的整组权重。上式在纸面合并这两部分，外层省去零组。

1. [Gate166Adaptive](Gate166Adaptive.lean) 对每个共享端口构型允许任意选轴，证明局部权重不变。
2. [Gate166Bijection](Gate166Bijection.lean) 证明 16 个代表和 16 个仿射平移的乘积精确覆盖 256 种掩码。[Gate166Orbit](Gate166Orbit.lean) 按这些轨道做逆变换。原先 whnf 超时源自直接比较两个有限全集实例，拆出 Finset.sum_congr 并由 ext 证明集合相等后正常通过。
3. [Gate166Filter](Gate166Filter.lean)、[Gate166Palette](Gate166Palette.lean) 给出特征标消项。只要某个 $c\in C$ 翻转一项符号，用 $z\mapsto z+c$ 配对即可把整项消去。
4. [Axis166](Axis166.md) 给出任意周期的两个平面势与三个绕行位。$D=\log_2|C|=2(mn+mp+np-m-n-p)+4$。69 组独立模二消元吻合。[Axis166Sector](Axis166Sector.py) 在 $4^3$ 将两个标志组的各 65536 项精确聚合成 62 与 1030 种乘积。
5. [Diag166](Diag166.md) 对依赖全构型的任意选轴证明强制标志计数。若 $a\le b\le c$ 是三半长，非零 K 时至少 $2^{g-c(a+b)+1}$ 种输出，227 组核验吻合。全体标志秩与强制标志计数的几何推导仍有纸笔步骤，Lean 各模块覆盖的等式见分报告。该下界限制逐构型记录符号的方案，允许对符号直接求和的方法仍待研究。
6. [Transport166](Transport166.md) 给出交替轨道下的二维零场 Ising 与四态 Potts 子问题及适用条件，普通轨道仍可带点场。

## 回放与接续

Lean 4.8.0，29 个目标，45 份本地源码含依赖，106 条公理报告，零警告，无 native_decide。回放用 python Replay166.py，核查用 python Audit166.py。完整验证日志 SHA256 91329463742c829a38dbb587c25d12da8db9e46cb7fe85884c9a63fc4d1bfb68。零组以外的外层标志仍有 $6mnp+1-D$ 个独立位。第 167 轮计划识别存活标志，消去归一化因子，研究符号可否沿单轴传递。这里没有给出三维模型的普遍闭式，也没有证明它不存在。

---

[上一轮](Resume165.md) · [复验说明](docs/2026-12-12.md) · [Lean 清单](Checked166.json) · [验证日志](Verified166.log) · [下一轮](Resume167.md)
