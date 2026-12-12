# 逐层首错序号与安全点的条件方程

采用 [Words151](Words151.md) 的首返词和 [Fold151Rank](Fold151Rank.lean) 的 rank。固定有限横截面 I、依次检验的格点列表 l、截断步数 R。全正层记 o。约定自旋 + 对应 false。设 N=|I|，物理情形下 l 无重复并覆盖 I。

## 1　逐层只需知道第一个错位

r(x)=rank l x 是层 x 中沿 l 首次出现 − 自旋的位置，序号自一开始。若检验全部通过，令 r=|l|+1。[Words151Rank.lean](Words151Rank.lean) 中的 pin_prefix 给出对 0≤a≤|l|，

    passed(true,l.take a,x)=true  ⇔  a<r(x).

声称整条轨迹的**可接受性**只依赖各层的 r 列表。矩阵元及路径权重仍依赖真实自旋。证明时若只比较某个 i 上的正负，容易忽略该层是否已经退出当前保留集合。具体归纳如下。

* 对当前语言 A，要求旧词的两端点和内部各层可独立换成相同 r 的层。只要旧词合法，替换后的词也合法。初始单边显然满足。
* 旧词端点满足当前已检验条件 s。对同时通过 s 的两层，r 相等保证下一次检验结果相同。若都通过，剩余列表的首错序号也相等。对没有通过 s 的内部层不作这个要求。
* 在 seek 和 narrow 中，先按旧词的真实长度切开替换后的路径。由归纳假设，替换后的旧词仍有效，故各旧切口仍通过 s。于是原先未通过本次检验的连接层仍未通过，最终通过的端点仍通过。新词的拼接完全保留。

对应的 Lean 命题是 map_cut、seek_same、narrow_same、run_same 和 word_same。最后，若 l 覆盖全部格点，r=|l|+1 的层只能是 o。拼接 k 个词时所有返回点仍是 o。由 pack_same 对任意同长度列表 a,b，有

    a.map r=b.map r  ⇒  [a∈pack o (words R l) k ⇔ b∈pack o (words R l) k].

反方向用相等关系的对称性。这里的覆盖条件对拼接是必要的保证，因为若 l 没有检验某些自旋，最终的高序号未必能唯一识别 o。

令检查过的位置集 B(x) 取自 l 的前 r(x) 项，包括首个错位。prefix_fixed 证明保留 B(x) 中的自旋即可保留 r(x)。l 无重复时，位置在 l.drop r(x) 中的任意一个自旋都可以改写，见 later_free、later_flip、replace_layer。更一般地，同层或不同层的多个点可以同时改写，只要都避开原来的 B(x)。

## 2　安全事件可由中心外的自旋判定

取 m 个自由内层，首尾固定为 o。用 [Bridge151Path](Bridge151Path.lean) 的 X 表示内层配置，slice X t 为第 t 层，word X 是 m 个内层后接 o，真实步数 m+1。事件 A 表示 word X 属于指定 k 词集。对内层点 v=(t,i)，若 i∉B(slice X t)，则称其安全。

给定一组点 C，事件“C 中所有点安全且 A 成立”在任意改写 C 时保持。这由第 1 节对原始配置中的安全点应用一次，再对改写后的配置使用相反方向即得。无须先假定新配置中的点安全。形式化见 safe_changes、safe_invariant、safe_fill。

这一加强直接给出条件方程。固定单点 v，令 gᵥ 任意依赖其他点，|gᵥ|≤1。取归一化残差

    Yᵥ(X) = (σᵥ−(w₊−w₋)/(w₊+w₋)) gᵥ(X) / 2，

其中 w₊,w₋ 为固定其他点时 v 两种取值的所有关联边权之积。对最近邻 Ising 权，其商为 tanh(K∑邻居自旋)。因为“v 安全且 A 成立”的指示函数不依赖 v 的取值，可将它乘进 gᵥ。按前述局部两权归并后得到

    ∑_{X∈A} W(X) 1_{v 安全} Yᵥ(X) = 0.

这里 W 为整条桥的实际矩阵乘积。形式化 [Words151RankGap.lean](Words151RankGap.lean) 的 site_zero 先对任意有限图在无自环的中心点证明普通条件消去。safe_zero 再加入受限路径与安全点指示函数。charged、per_layer 和 all_layers 给出

    |∑_{X∈A} W(X) ∑_{所有内点 v} Yᵥ(X)|
       ≤ ∑_{X∈A} W(X) ∑_{t=1}^m r(slice X t).

只需逐个点应用条件消去，再用 |Yᵥ|≤1 和 |B(x)|≤r(x)。测试函数无需在不同中心之间相互独立。

## 3　真实长度求和与归一化

[Fold151RankGeneral](Fold151RankGeneral.lean) 的 score 对到达层求和，因此

    score(l,word X) = ∑_{t=1}^m r(slice X t) + r(o).

末项 r(o)=N+1，允许在总残差中再加入整个末端固定层。具体地，在 Words151Rank.Local l G Y 中，要求所有内层存在上述有界外部函数 gᵥ，使得

    |Y(word X)−∑_{内点 v}Yᵥ(X)| ≤ r(o).

对于第 k+1 词的拼接，只需对 m≥k 检查此条件。首尾同为 o，沿纵向成圈读取局部函数时，若周长大于支撑直径，中心外的观察点不会因绕圈而等于该中心。固定层残差的绝对值至多 N。自由横截面的边界邻居仍按真实图计算。要对照横向周期读法，可以令横边界的中心测试函数为零，再另计其占比。若支撑半径为 r，另一种充分条件是三个方向的周长都超过 2r。

selected_sum 将实际长度等于 m+1 的受限词路径与 X∈A 一一对应。separate_single 验证横边无自环即可在真实层图上对任一内点作上述两权条件消去。用 [Bridge151Ising](Bridge151Ising.lean) 的真实权重，fixed_length 对固定长度的全部项乘共同因子 z^(m+1)，然后 rank_bound 按长度加起来。记 total 为 [Fold151RankMean](Fold151RankMean.lean) 中对 k+1 个词的加权和，span 为物理步数，value 为实数化的 score。任意 z≥0 都有

    |total Y| ≤ total value.

若 q=exp K、t=tanh K、横向最大度至多 D，z>0 满足首返方程且 αz≤L，α 是原始正矩阵的 Perron 根，令 a=1+[2(q^(D+2))²]⁻¹。physical_bound 将上式直接接到 Fold151Rank.physical_mean，

    |total Y| / total span ≤ log(2aL)/log a.

因此再按横截面点数 N 平均，条件残差不超过 log(2aL)/(N log a)。这是有限截面上的条件残差估计。应用时仍需为具体观测给出 Local 的分解，并处理横向边界。这里没有推出无限格关联函数的同阶收敛速度。

## 4　复验

[Words151Rank.log](Words151Rank.log) 与 [Words151RankGap.log](Words151RankGap.log) 为 Lean 4.8 编译输出。两模块引用共同的 Fold151Rank.rank、Words151.pack 和 Bridge151.word，使用同一套步长和截断定义。没有新增公理或数值判定依赖。
