# 第 169 轮　两个耦合相关的半边长模型

原目标为均匀、零场、最近邻三维简单立方 Ising 模型的解析解。接续[第 168 轮](Resume168.md)。

## 整格递推

粗边长记为 $m,n,p\ge1$。物理点 $v=2a+x$ 属于两个块 $A_a,B_{a+x}$。写自旋为 $s_v=q_v\alpha_a\beta_{a+x}$。将所有 q 按可由上述两端翻转互达的关系分组，选一个代表，轨道集记为 $\mathcal Q$。对正向细键 $v\to w$，某一端块坐标相同，另一端沿该轴前进一步。相同端的自旋平方为 1，乘积只保留另一端的一条粗键。以改变的一端为 $H$，把落在同一粗键上的四条细键相加，
$$J^H_{a,i}(q)=\sum_{(v,w)\mapsto(H,a,i)}K_{v,i}\,q_v q_w.$$
保留任意实数逐键耦合，可得
$$Z_{2m,2n,2p}(K)=\tfrac12\sum_{q\in\mathcal Q}
 Z_{m,n,p}(J^A(q))\,Z_{m,n,p}(J^B(q)),\qquad
|\mathcal Q|=2^{6mnp+1}.$$
统一耦合时第一步只产生 $0,\pm 2K,\pm4K$。两个半边长模型以同一 $q$ 为条件，余下求和不可直接替换成各自平均。单点基例为 $2\exp(K_x+K_y+K_z)$，保留自环。该公式能在边长为二次幂的周期立方盒上反复使用，指数个符号仍使它不构成所求的通用闭式。

* [Coarse169Grid](Coarse169Grid.lean) 验证真实格点的两种移动与每粗键四个原像。[Coarse169Orbit](Coarse169Orbit.lean) 验证轨道划分及重数。[Coarse169Split](Coarse169Split.lean) 接到原始 Z。
* [Coarse169Torus](Coarse169Torus.lean) 证明恰有两个整体翻转，[Coarse169Count](Coarse169Count.lean) 给出轨道数。[Coarse169Link](Coarse169Link.lean) 把两套坐标与普通周期格逐键对齐。[Coarse169Recur](Coarse169Recur.lean) 的 recursion 和 base 证明同一 perZ 定义下的递推与单点值。Lean 中边长以正整数的前驱作参数。
* [独立整数逐系数核对](Coarse169.md) 含六组小盒验证和 $4^3$ 反例。相同的 A 侧合并耦合可以对应不同的 B 侧配分函数。这些枚举及以生成树取代表的实现单独提供，Lean 证明使用任意轨道代表。
* Lean 4.8.0 统一验证 7 个目标、含依赖 20 个文件，56 条公理报告，零警告，无 native_decide。python Replay169.py、python Audit169.py。日志 SHA256 ae602900fb7a8ee89e27d1cf980201f3643b7253b3fcbcf7b8c07c56b6ee3712。

下一步对 $m,n,p\ge3$ 的二部图，把 $q$ 排成稀疏符号矩阵 Q。A 侧耦合来自 $QQ^\mathsf T$ 的轴向元素，B 侧来自 $Q^\mathsf TQ$。尝试加入前者的面对角与体对角元素，证明恢复另一侧还需多少信息。

---

[上一轮](Resume168.md) · [复验说明](docs/2026-12-12.md) · [Lean 清单](Checked169.json) · [验证日志](Verified169.log) · [下一轮](Resume170.md)
