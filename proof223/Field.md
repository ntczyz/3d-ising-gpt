# 第 223 轮　铁磁 Ising 模型的外场与协方差矩阵序

## 1　定理与范围

有限顶点集 $V$，配分函数
$$
 Z(h)=\sum_{\sigma\in\{-1,1\}^{V}}\exp\Big(\sum_{i,j}J_{ij}\sigma_i\sigma_j+\sum_i h_i\sigma_i\Big),\qquad J_{ij}\ge0.
$$
双和遍历有序对。无向边可以只指定一个方向为 $K$，也可以各方向分配 $K/2$。允许自环，它们给一个公共常数。写 $C_h$ 为自旋向量的协方差矩阵。

**有限图比较。** 若逐点 $h_i\ge|g_i|$，则
$$
 \boxed{\quad Z(h)\ge Z(g),\qquad C_g-C_h\succeq0.\quad} \tag{1}
$$
第二项确切地说是对**每个实向量** $c$ 都有
$$
 \operatorname{Var}_g\!\left(\sum_i c_i\sigma_i\right)
 \ \ge\
 \operatorname{Var}_h\!\left(\sum_i c_i\sigma_i\right).
$$
主定理 [Field223.signedField](Fields223.lean) 直接从 [有限权重](Gibbs223.lean) 得到这一全称式，不用假设 GHS、FKG 或热力学极限。形式化中允许活跃集 $S\subset V$。不活跃自旋只给共同因子 $2^{|V\setminus S|}$，取 $S=V$ 即是上式。

在非负场内，沿任一坐标求导得 $-\partial_{h_i} C_h\succeq0$。有限图可交换偏导，所以每个局部磁化 $m_i(h)$ 对全部场变量联合凹。这是 (1) 的微分推论。这里关心的是任意带负号的测试方向，例如 $\sigma_x-\sigma_y$。[Lebowitz 对 GHS 的证明](https://www-fourier.ujf-grenoble.fr/~coquilll/files/Lebowitz_GHS74.pdf)控制逐项的三阶截断相关。仅从矩阵每个元素非负，不能推断该矩阵正半定。例如 $\left(\begin{smallmatrix}1&2\\2&1\end{smallmatrix}\right)$ 在 $(1,-1)$ 上为负。本项目对 (1) 下文给出独立证明，未据此判断文献优先权。

## 2　为什么要把配分函数也带进归纳

对顶点数、$h$ 的非零坐标数依次归纳，同时证明两项。若 $h=0$，则 $g=0$。否则选一个非零坐标 $j$，先将两场的这个坐标都设为零。这对场可直接使用第二层归纳假设。

给定 $\sigma_j=\pm1$ 后，余图上两个场分别变成
$$ h_i\pm(J_{ij}+J_{ji}),\qquad g_i\pm(J_{ij}+J_{ji}). $$
按 $h+,h-,g+,g-$ 顺序，余图的配分函数记为 $A,B,C,D$。对给定的 $\sum_{i\ne j} c_i\sigma_i$，对应方差记为 $U,V,W,T$，$h$ 两支条件均值之差记 $H$，$g$ 两支之差记 $G$。$h+$ 逐点支配其他三支场的绝对值，故在更少顶点上应用归纳假设得
$$ A\ge B,C,D,\qquad U\le V,W,T . $$
清零的归纳又给 $A+B\ge C+D$。写 $u=e^{h_j},\,w=e^{g_j}$，则 $u\ge1,\ u^{-1}\le w\le u$。恢复外场，需比较 $uA+B/u$ 与 $w C+D/w$。两者之差乘 $u$ 等于
$$
 (A+B-C-D)+(uw-1)(A-C)+(u/w-1)(A-D)+(uw-1)(u/w-1)A.
$$
四项非负。分区和比较完成。

## 3　消掉测试系数产生的中间项

清零时两种场下 $\sigma_j=+1$ 与 $-1$ 的概率比分别是 $a=A/B,\ b=C/D$，记 $p=a/(1+a), q=b/(1+b)$。设 $x=2c_j$。由条件方差分解
$$
 \operatorname{Var}_h=pU+(1-p)V+p(1-p)(x+H)^2.
$$
同理写出 $g$ 的式子。将 $\operatorname{Var}_g-\operatorname{Var}_h$ 除以 $1-p$，恰得
$$
 Q(x)=d+s(x+G)^2-p(x+H)^2,\qquad s=q(1-q)/(1-p)>0,
$$
$$
 d=\frac{1+a}{1+1/b}(W-U)+\frac{1+a}{1+b}(T-U)-(V-U).
$$
清零的归纳包含**所有** $c_j$，所以 $Q(x)\ge0$ 对全部实数成立。量词非常重要。写 $R=1/p-1/s$，则
$$
 (\forall x,\ Q(x)\ge0)
 \quad\Longleftrightarrow\quad
 d\ge0,\quad R\ge0,\quad dR\ge(G-H)^2.\tag{2}
$$
取 $x=-G$ 得第一项，首项系数非负给第二项。配方恒等式
$$
 (s-p)Q(x)=(s-p)d-sp(G-H)^2+\big((s-p)x+sG-pH\big)^2
$$
处理 $s>p$。若 $s=p$，则一次函数全程非负要求 $G=H$。这也是 (2) 的退化情形，整个论证未除以可能为零的 $s-p$。

## 4　恢复外场后哪几个量单调

核心分解是
$$
 \boxed{\quad R=\left(1-\frac b a\right)\left(1-\frac1{ab}\right)\frac a{1+a}.\quad} \tag{3}
$$
因 $a\ge1$，$R\ge0$ 蕴含 $b\le a,\ ab\ge1$。恢复坐标 $j$ 后
$$
 a'=au^2,\qquad b'=bw^2.
$$
$a'\ge a,\ b'/a'\le b/a,\ a'b'\ge ab$，所以 (3) 三个非负因子均不减。$d$ 也不减。具体地，对 $0<y\le x,\ x'\ge x,\ y'/x'\le y/x$，有
$$ \frac{1+x'}{1+y'}\ge\frac{1+x}{1+y}. $$
这是因为 $y'-y\le (x'-x)y/x\le x'-x$ 且 $x y'\le x'y$。对 $(x,y)=(a,b),(a,1/b)$ 各用一次，$W-U,T-U\ge0$，最后的 $V-U$ 与场恢复无关。故 (2) 在新场下保留，完成双重归纳。所有余图条件均值的差仅以固定的 $(G-H)^2$ 进入比较。

## 5　反例与实际核验

[独立程序](Check223.py)从整数自旋求和生成协方差分子，通过精确有理 Schur 补和零主元检查覆盖所有测试向量，和归纳证明的计算次序不同。[运行日志](Check223.log)中，四点有标号全部 64 个简单图各比较 $3^4$ 种外场，共 5184 组。另在带三种键强的正方体上检查 144 组异号场。仅单点加场对零场的比较矩阵在例中秩一。

* 若把条件放松成 $|h_i|\ge|g_i|$，两个自旋就会失败。等号键与异号键权比为 $2:1$。$g=(\log 2,\log 2)$，$h=(\log 2,-\log 2)$，第一点方差从 $24/49$ 增到 $96/121$。
* 一般非线性观测量也不能代入。仍用同一条键，零场与两个场均为 $(\log 2)/2$ 比较。两点全正的概率从 $1/3$ 增到 $4/7$，其指示函数的方差从 $2/9$ 增到 $12/49$。

| 核心步骤 | Lean 源码 |
|---|---|
| 二次式的充要条件及退化 | [Quad](Quad223.lean) |
| 概率比因式、场恢复与分区和 | [Odds](Odds223.lean)、[Shift](Shift223.lean) |
| 有限图权、翻转配对、原始和及条件方差 | [Gibbs](Gibbs223.lean)、[Pin](Pin223.lean)、[Fold](Fold223.lean)、[Mix](Mix223.lean) |
| 清零后仍可自由改变测试系数、单点归纳、完整定理 | [Reset](Reset223.lean)、[Transport](Transport223.lean)、[Fields](Fields223.lean) |

[路线对照](../research/routes/223-field.scan.json) · [清单](Checked223.json) · [原日志](Verified223.log)。重放 `python -B -X utf8 proof195/replay.py --round 223`。有限图 (1) 是这里的完整机证结论。末端取无限体、在外场上微分以及临界点速率需各自论证。
