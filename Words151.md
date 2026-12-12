# 嵌套首返词的唯一解码和长度加权平均

[Words151.lean](Words151.lean) 直接导入 [ReturnTest150](ReturnTest150.lean)，对任意有限横截面、任意逐点顺序 l、任意截断步数 R 建立原矩阵与路径展开的精确等式。[Words151Mean.lean](Words151Mean.lean) 进一步将首返词的积概率与实际桥路径对接，证明 [Renewal151](Renewal151.md) 第 1 节的长度加权循环平均等式。

## 1　如何数一步

一个从 i 到 j 的词由内部顶点列表 a 表示，路径是 i,a₁,…,aᵣ,j。实际步数 travel(a)=r+1，空列表表示一条边。weight M j i a 是 r+1 个矩阵元沿路径的乘积，参数顺序为终点在先、起点在后。初始每一对端点只有一个空列表。

若当前有效集合的指示函数为 s，词族 A 的不变量 valid A s d 包含三条事实。

* 两个端点都满足 s。
* 所有内部顶点不满足 s。
* 每个词的实际步数至多 d。

下一次保留条件为 p。第一步取旧词，若末点满足 p 即结束，否则由该点再开始。函数 seek A p R 在至多 R 个旧词内停止，narrow 再要求出发点满足 p。对一条保留路径，其旧词数量恰为

    blocks(s,a)=1+|{r : s(aᵣ)=true}|.

这里按位置计数，某个顶点重复出现也逐次计入。seek_spec 证明 blocks≤R 且 travel≤blocks·d。内点若在旧词内部就不满足 s，若在连接处就不满足 p，因而新的内部顶点全部避开 s∧p。初始 d=1，逐次得到实际长度上界 R^|l|。R=2 时上界是 2^|l|。每个词是截断规则挑选出的首返轨迹，长度上界没有保证所有同长度首返轨迹都入选。

## 2　为什么集合并不漏掉乘法重数

首次命中旧集合 s 的位置是唯一的。具体地，若

    a ++ x::c = b ++ y::e，

且 a,b 的内部均避开 s，x,y 都满足 s，则 a=b、x=y、c=e。split_first 对列表头逐一剥离。直接返回的情形没有任何这样的旧集合内点，所以与所有多词接续互斥。给定连接点 x，前后两段拼起来的映射单射，不同 x 对应的像互斥。这三个性质分别用于 direct_disjoint、via_eval、cross。由此应用有限集合的 sum_union、sum_image、sum_biUnion 都能保留每条真实路径一次。

新语言的矩阵求值遵守 Return150.step 的恒等式。若 A 对应 K，P 是 p 的对角指示，Q=I−P，则

    eval(seek₀)=0，
    eval(seekᵣ₊₁)=K P + K Q eval(seekᵣ)，
    eval(narrowᵣ)=P eval(seekᵣ).

在任意实矩阵 M 上代入 zM 并迭代。以 o 表示全正层，U=words R l 是最终从 o 到 o 的词集，得到 first_return_sum

    Return150.test R l M z = ∑_{a∈U} z^travel(a) weight M o o a.

全正层 o 经每次固定都保留，word_bound 因而同时给 o∉a 和长度界。即使 l 还没有扫遍所有点，这个不含 o 的结论也成立。不同真实路径可能给同一长度或同一数值的乘积，等式按路径求和。

## 3　拼接 k 个词与全部固定长度的桥

spell o [a₁,…,aₖ] 依次记录每个词的内点和最后的 o。省略最初的 o，所以拼接后的列表长度等于真实步数之和。对这样的字符串，从左向右每遇到一次 o 就结束一词。decode 证明整列词唯一，包含词数也唯一。连续两个 o 对应中间的一步返回。零个词才给零步路径。pack o U k 是这些字符串组成的有限集合，pack_iff 给出它与实际拼接的充要关系，unique_word_count 排除不同 k 的重叠。

productPath M i w 是从隐含的起点 i 出发、按 w 逐个到达的矩阵元乘积。power_sum 给

    (Return150.test R l M z)^k
       = ∑_{w∈pack o U k} z^|w| productPath M o w，
    k ≤ |w| ≤ k R^|l|.

由于 w 记录最后到达层，指数是 |w|。与第 1 节只记录内部顶点的约定差一。

bridges j m 的 m 表示自由内点数，全部路径由 m 个任意顶点和末点 j 构成。真实长度是 m+1。bridge_sum、pack_subset、bridge_major 分别证明

    ∑_{w∈bridges j m} productPath M i w = (M^(m+1))ᵢⱼ，
    {w∈pack o U (k+1) : |w|=m+1} ⊆ bridges o m，
    非负函数在左边集合的和 ≤ 它在右边集合的和。

by_length 按真实长度分组。若非负函数在每个 m+1 步全桥集的和至多 2^(−m−1)，则由 half_bound，它在 k+1 词集合的和至多一。这里对某个具体局部函数取得全桥上界的工作独立于本引理。

## 4　把每个真实出发层计入恰一次

[Words151Mean.lean](Words151Mean.lean) 先处理一般有限字母表 A。令 p(a)≥0、Σp(a)=1，每个字母携带非空层列表 u(a)，长度 ℓ(a)。独立抽取 k 词，以 Fin k 标号。mass 是积概率，avg 是对整个词列的期望。记可观测量 f 读取连续 b 层，1≤b≤k。

对首词的所有起点 t=0,…,ℓ(a₀)−1，顺序拼接出发层列表、丢弃前 t 层，读取接下来 b 层并相加，得到 scan。首词至少剩一层，其后 b−1 词各至少一层，故读取内容在前 b 词之内。enough、scan_prefix 证明这个断言，允许起点是首词的最后一层。

以每个词为首词依次旋转 k 词列表，分别作 scan 并求和，得到 circle。exchangeable 证明任意置换保持积平均。marginal 将第 b 词后的所有字母求和消掉。one_start 和 all_starts 由此得到任意连续 b 词函数在每个旋转下有同一期望，所有起点的期望之和正好乘 k。于是 numerator、expected_length 和 circle_mean 给出

    Eₖ circle = k E_b scan，
    Eₖ Σᵢ ℓ(aᵢ) = k Eℓ，
    (Eₖ circle)/(k Eℓ) = (E_b scan)/(Eℓ).

分子先取期望。若对每个样本先除以其随机总长度，再求期望，就改变了抽样规则。任意有限横向求和或平均都可并进 f。Lean 中 b+1 与 k+1 用来表示这里的正整数 b 与 k。

对真实词集取 Letter R l 为其元素类型，depart a=o::a，law M z a=z^travel(a) weight M o o a。若 test R l M z=1，law_sum 给归一化。M 非负且 z 非负时 law_nonneg 给每项非负，mean_pos 给 Eℓ≥1。stationary 是该真实词分布上的循环等式。

最后，coded x 给词列 x 的到达层，layers depart x 给它的出发层。departure_identity 证明

    layers depart x ++ [o] = o :: coded x.

coded_injective 和 coded_onto 证明固定 k 下实际词列到 pack 的双射。coded_mass 对齐每条路径的积概率。由 avg_pack，对任意完整到达层列表函数 g，

    Eₖ g(coded x) = ∑_{w∈pack o U k} z^|w| productPath M o w · g(w).

pack_length_mean 将 g(w)=|w| 的右侧直接化为 k Eℓ。所有等式均适用于有指定起点的路径。旋转用于比较期望，未对路径按循环等价取商。

## 5　复验范围

两份文件使用 Lean 4.8，输出见 [Words151.log](Words151.log)、[Words151Mean.log](Words151Mean.log)。前者验证逐点首返、拼接、固定长度桥比较及几何和；后者验证概率、层长度、循环平均、实际拼接权重。无限格弱极限和 Gibbs 态分类不属于这两个文件的形式化范围。
