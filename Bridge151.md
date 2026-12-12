# 真实 Ising 桥上的分组与完整体积残差界

[Bridge151Full.lean](Bridge151Full.lean) 中的 **Bridge151.Square.full_square** 从 [第 150 轮](Resume150.md) 的二步首返截断得到有限宽度、有限词数的完整平均界。取 $K>0$、$q=e^K$、$t=\tanh K$。横截面为自由边界的 $W\times W$ 正方形，$W\ge1$。横边按正坐标方向记一次。消元顺序覆盖全体格点且无重复。给定半径 $r\ge1$，拼接 $k+1$ 个词，将每条轨迹上的点值先求和再取平均，除以 $W^2$ 乘平均真实长度，所得量记为 $A$。若内部点值为

$$
Y_i=\frac{\sigma_i-\tanh(K\sum_{j\sim i}\sigma_j)}{2}\,g_i,
$$

其中 $|g_i|\le1$ 且只读取 i 周围半径 r 的去心盒，边带及首尾处的点值任取绝对值至多一的延拓，则

$$
 |A|\le
 \frac{1+(r+1)^3\log\!\bigl(2(1+e^{12K})\bigr)+4r}{W}
 +\frac{2r}{k+1}.                                                     \tag{1}
$$

此处几何尺寸 W、r 和词数 $k+1$ 均为整数。测试函数可随内部位置和桥长改变。定理还给出所用二步标量方程正根的存在唯一性，计算 A 的轨迹概率为 $z_*^\ell$ 乘传递矩阵元之积。式 (1) 控制单点条件方程的残差。完整局部自旋分布的识别及极限论证见 [Renewal151](Renewal151.md)。

## 自旋权分块

[Bridge151.lean](Bridge151.lean) 处理有限图上带标号的任意正二元因子。固定全正端点用缺省端点表示，允许相同两点间有多个因子。若每个因子的两端至多一端属于中心集 C，固定外部 x 后有

$$
 W(x[C\leftarrow s])=W_{\mathrm{out}}(x)\prod_{i\in C} w_i(x,s_i).
$$

$W_{\mathrm{out}}$ 是不接触 C 的因子之积。$w_i(x,b)$ 是所有接触 i 的因子在第 i 位取 b 时的乘积。中心替换后 $w_i$ 的两种取值均不变。假定测试函数亦只读 C 外，应用 [Local151](Local151.lean) 的独立中心不等式即可控制每一组外部条件下的指数乘积。

[Bridge151Group.lean](Bridge151Group.lean) 将 $(x,s)$ 的 C 位互换。这个对合说明

$$
 \sum_x\sum_s f(x[C\leftarrow s])=2^{|C|}\sum_x f(x).
$$

两侧条件不等式求和后，共同重数精确消去，得到完整有限图权下的指数不等式。

## 转换成真实全正桥

固定 $m\ge0$。**Lean 中 m 表示自由层数，实际长度为 $\ell=m+1$。** 首尾层是全正，时刻 $1,\ldots,m$ 是自由配置。列表中依次存放所有自由层和末端全正层。它与 [Words151](Words151.lean) 的 $\mathrm{bridges}(+,m)$ 一一对应。

[Bridge151Path.lean](Bridge151Path.lean) 验证该双射及以下半横权合并。令 $x_0=x_{m+1}=+$，

$$
 \prod_{j=0}^m T(x_j,x_{j+1})
 =
 \prod_{j=0}^m V(x_j,x_{j+1})D(x_{j+1}).
$$

左边出发、到达各带半权 $H$，相乘恰为 $D$。横向各边在到达层取 $q^{\sigma_i\sigma_j}$，竖向各点在相邻层取 $(1+t\sigma_i\sigma_j)/2$。末端固定层的横边常数也保留。[Bridge151Ising.lean](Bridge151Ising.lean) 在 $m=0$ 和任意更多自由层时一并证明了上述真实图权与逐项路径权相等，并给出固定 m 的 **bridge_group**。

[Bridge151Field.lean](Bridge151Field.lean) 逐边证明

$$
 w_i(+)\,e^{-Kh_i}=w_i(-)\,e^{Kh_i},\qquad h_i=\sum_{j\sim i}\sigma_j.
$$

因此两种权的差除以和恰等于 $\tanh(Kh_i)$。竖边的标量归一化无需另作修正。[Bridge151Centers.lean](Bridge151Centers.lean) 把无相邻点条件拆为同层无横边、同柱无连续时刻两条检查。**physical_group** 给任意 $|u|\le1$ 的结果

$$
 \sum_{w\in\mathrm{bridges}(+,m)}
 w_T(w)\exp\!\Bigl(u\sum_{i\in C}Y_i-u^2|C|\Bigr)
 \le \sum_{w\in\mathrm{bridges}(+,m)}w_T(w).
$$

因子应用于所有固定长度的桥。先对拼接词施加切口条件再断言中心条件独立，通常会失去所需的因式分解。[Budget151](Budget151.lean) 依靠路径权非负及唯一解码，从全部桥的和降到选中轨迹的和。

## 三坐标着色与边界

[Bridge151Color.lean](Bridge151Color.lean) 按自由层序号及两个横坐标模 $r+1$ 分为 $(r+1)^3$ 类。自由层序号等于真实时刻减一，颜色只差固定置换。同色两点若在三个坐标上的差均至多 r，就必为同一点。因此每一类满足独立集条件，且任一去心盒上的测试函数只读本类中心集以外的值。每个中心恰计一次。

[Bridge151Budget.lean](Bridge151Budget.lean) 验证 [Gibbs151](Gibbs151.lean) 中的 Colored 条件和总计数上界，再调用 two_step。[Bridge151Square.lean](Bridge151Square.lean) 将其具体化为真实方格，分别证明位置映射单射、每条横边是单位步、每个位置度数至多四且总点数恰为 $W^2$。

[Bridge151Boundary.lean](Bridge151Boundary.lean) 取内部 $r\le x,y<W-r$ 和 $r\le j<\ell-r$。自由层编号从零计时 $j$ 为编号加一。内部精确大小为

$$
 |D_m|=(\ell-2r)_+(W-2r)_+^2,
 \qquad W^2\ell-|D_m|\le 4rW\ell+2rW^2.
$$

[Bridge151Extend.lean](Bridge151Extend.lean) 证明内部和与各颜色之和一致，保留边界的任意有界延拓最多多付上述缺失点数。[Bridge151Full.lean](Bridge151Full.lean) 按根定义的概率对所有轨迹加权，并用平均真长度至少为 $k+1$，得到 (1)。整个计算允许内部为空。

## 形式化边界

本支的 12 个 Lean 文件均在 Lean 4.8 环境实编。最后定理对任意给定的有界延拓和局域读数成立，具体使用时需验证所用延拓在内部与给定局域残差一致。词循环平均对词数的独立性、极限态的紧性与 Gibbs 态分类属于另外的论证。
