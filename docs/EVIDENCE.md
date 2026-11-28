# 证据对照表

> 这张表把 `docs/SUMMARY.md` 中的关键主张映射到具体文件、定理名和验证等级。  
> **等级定义**：L1 = Lean 4.8 内核检查；L2 = 数值/区间证书；L3 = 纸面数学论证；L4 = 文献审计/外部输入。  
> **读法**：一行只支持“主张”栏写的那句话；右栏写它**不能**推出什么。不要把 L1 的代数证书当成端到端物理定理。

---

## A. 模型与形式化底座

| # | 主张 | 证据 | 等级 | 关键限定 |
|---|---|---|---|---|
| A1 | 项目从零定义了三维简单立方 Ising 的有限模型、边集展开、小盒谱 | `Ising.lean`（`spinSum`、`even_degree_filter`、`cube_spectrum`、`cube_bound`） | L1 | 只覆盖明确写出的小盒/组合恒等式；不是无限体 |
| A2 | 有限图上的自旋求和可以化为偶边子图计数 | `Lattice.lean`、`SizeFlow.lean`、`LowerDimensional.lean` | L1 | 代数/组合层；物理极限另证 |
| A3 | 项目建立了可重编的 Lean 工程（746 个文件、约 4,437 条声明） | `Verify130.log`、`Verify131.log`、`Verify132.log` | L1/L2 | 只说明“这些模块通过”；不说明每个物理主张都形式化 |

## B. 严格数值夹界

| # | 主张 | 证据 | 等级 | 关键限定 |
|---|---|---|---|---|
| B1 | 在 $K^*=0.221654626$，$p(K^*)>0.77749749466378$ | `Tube27.md`、`Tube27.lean`、`Tube27.py` | L2 + L1 代数 + L3 GKS/极限 | 只对一个十进 $K$；GKS 与极限是纸面输入 |
| B2 | 同一 $K^*$，$p(K^*)<0.77904369571431$ | `Screw27.md`、`Screw27.lean`、`Screw27.py` | L2 + L1 代数 + L3 二重覆盖/极限 | 上界来自螺旋商格；浮点区间非端到端 Lean |
| B3 | 合并夹宽 $0.00154620105053$，约为中心值的 0.199% | `Tube27.md`、`Screw27.md` | L2 | 不是对 $K$ 一致；不是 $K_c$ |
| B4 | 第 22–27 轮下界逐步提高：0.77737195136818 → 0.77744357554037 → 0.77749749466378 | `CausalBox22.py`、`SeamTube26.md`、`Tube27.md` | L2/L3 | 每次改进来自不同有限证书；不能外推为“必然收敛到真值” |
| B5 | 在 $0\le K\le K_c$ 上，混合两尺度压力误差可为 $O(R^{-5/3})$ | `Joined28.md`、`Review27.md`、`Octa27.md` | L3（条件） | 条件于 GKS/DSS/Lebowitz/红外输入；无显式常数；不是临界指数 |
| B6 | 夹界可排除落在区间外的候选公式 | `LiteratureAudit59.md` 的四阶/六阶判据 | L2/L4 | 只排除“给出同一 $p(K^*)$”的候选；不排除只给 $K_c$ 的猜想 |

## C. 低温解析支

| # | 主张 | 证据 | 等级 | 关键限定 |
|---|---|---|---|---|
| C1 | $C(w)=1-\sum a_jw^j$ 在 $\Vert w\Vert<1/70$ 内绝对收敛且解析 | `Resume130.md`、`CubicBranch130.lean`（`cubic_ising`、`analytic`、`complex_branch`） | L1 + L3 组装 | 低温端；$K>\frac12\ln70\approx2.12425$ |
| C2 | 系数算到 48 阶；$a_{48}=-70354044348$ | `BrickLT130.lean`（`exact_table`）、`Resume130.md` | L1/L2（`native_decide`） | 48 阶不是历史纪录；有限表到无限体系数需书面装配 |
| C3 | 48 阶截断尾界 $\le\frac{2}{25}(70\Vert w\Vert)^{50}$ | `Resume130.md`、`LimitWall130.lean` | L1 + L3 | 只在 $\Vert w\Vert<1/70$；不是临界区误差 |
| C4 | $w=1/140$ 时 48 阶部分和 $=0.99999999999946875875856654\ldots$，尾界 $\le7.106\times10^{-17}$ | `Resume130.md` | L2 | 数值核对；不是新物理 |
| C5 | 对所有 $0<w\le1$，$1-C(w)\ge4w^6/(1+2w^6+w^{10})$ | `PairBox130.lean`（`cubic`）、`PairLower130.lean` | L1 + L3 | 全温下界；不是上界，不给临界指数 |
| C6 | 真实最近邻相关展开到 29 阶（最高非零偶数阶 28），尾界 $\le\frac{2}{25}(70\Vert w\Vert)^{30}$ | `UnionJet131.lean`（`through29`、`physical_error`）、`Resume131.md` | L1/L2 | 与 48 阶链互相校验；不是 48 阶的替代 |
| C7 | 不存在 $\deg_w\le5$ 的非零 $P(w,C)$ 使 $P(w,C(w))\equiv0$ | `CubicFirst130.lean`（`correlation_polynomials`）、`GermPoly130.lean`（`disk_no_relation`） | L1 | 对 $C$ 的次数不限；不排除更高 $w$ 次数 |
| C8 | 不存在总次数 $\le8$ 的非零多项式关系 | `AlgebraLT130.lean` | L1 | 只到总次数 8；不是超越性 |
| C9 | 正坐标单调折线整族可精确求和 | `Resume131.md`、`WalkProduct131.lean`、`WalkEnergy131.lean`、`DirectedRod131.lean` | L1 + L3 | 只覆盖单调正向折线；剩余形状未求和 |
| C10 | 厚度 $r$ 平板首次漏项在 $p=12r+6$，残量 $(2p/3)M_r$ | `Inscribed131.lean`（`residual`）、`SlabFailure131.lean`、`SlabOrder131.lean` | L1 + L3 | $M_r$ 为特定多立方体计数；不是所有形状 |
| C11 | $M_1=32$、残量 384；$M_2=2401$、残量 48020 | `SevenGap131.lean`、`Resume131.md` | L1/L2 | 两个具体厚度；不是一般 $r$ 的闭式 |
| C12 | 三臂三脚架整族由 $w^4d^2+(1-w^4)d-w^2=0$ 控制 | `Resume132.md`、`TreeRealRatio132.lean`（`corner_limit`）、`TreeDerivative132.lean`（`energy_limit`） | L1 + L3 | 固定三正交方向、三个臂长；其他嵌入/复杂树/网格环仍贡献 |
| C13 | 无弦环配分降到两个特征根的幂和 | `CycleTrace132.lean`、`CycleRectangle132.lean` | L1 | 只覆盖真实无弦环；不是所有圈 |
| C14 | 边集分布可化为有限线性方程，有限体解唯一 | `CoverRecurrence132.linear`、`CoverChain132`、`CoverUpdate132`、`CoverMix132` | L1 + L3 | 唯一性依赖体积；临界点体积一致收敛未证 |

## D. 可解切片与谱结构

| # | 主张 | 证据 | 等级 | 关键限定 |
|---|---|---|---|---|
| D1 | 双行任意宽有精确谱带/生成函数 | `Width37.md`、`AllWidth36.md`、`Grade44.md` | L1 + L3 | 有限宽/双行；不是三维体 |
| D2 | 自由 $2\times4$ 标量序列一般阶 41 | `Width31.md`、`Width31Hankel.lean` | L1/L2 | 特定截面；不排除其他表示 |
| D3 | 斜管 $n=4,5,6,7$ 主根次数 16,32,84,212 | `Resume98.md`、`Perron97.txt`、`Group98.lean` | L1/L2 | 特定斜管族；有理温度特化 |
| D4 | 斜管 $n=4,5$ 主根 Galois 群 $S_{16},S_{32}$，不能有限次根式解 | `Resume98.md`、`Group98.lean`、`OldSpectra98.lean` | L1 + L3 | 只排除根式；不排除微分方程/特殊函数 |
| D5 | 两个物理十字拼接的配对 Galois 群升到 $S_{30}$ | `Resume54.md`、`Double54.lean` | L1/L2 | 特定拼接；不是全格 |
| D6 | 旧谱 + 新主根时 $S_{20}$ 排除根式 | `Resume33.md`、`Resume98.md` | L1 + L3 | 特定有限截面 |
| D7 | 三层消去精确等于二维零场期望的平方 | `Resume111.md`、`PlaneField111.lean` | L1 + L3 | 条件于固定外层；仍需完整二维多源信息 |
| D8 | 不存在逐配置精确、有限作用距离的边界因子分解 | `Resume111.md` 交叉比公式 | L3 | 不排除辅助自旋/全局重求和 |

## E. 受控不可能性

| # | 主张 | 证据 | 等级 | 关键限定 |
|---|---|---|---|---|
| E1 | 固定有理 $t$ 时，模 1009 秩证书排除 $<16$ 阶常系数周期迹递推 | `RESEARCH-STATE.md` 第 11 轮条目、相关 Lean 证书 | L1/L2 | 只排除该阶数/该类递推 |
| E2 | 特定消元顺序中四体对数系数严格为负，不能精确写纯二体 | `TetrahedralPeel.lean`（`quartic_log`、`quartic_strict`） | L1 + L3 | 只对该消元顺序；换顺序/保留四体未排除 |
| E3 | Pfaffian 表示类最小亏格 $4g\ge4+L^2(L-3)$；$L=4$ 至少 1024 项 | `SolutionHistory84.md`、`History84.lean` | L1 + L3 | 只在 Regge–Zecchina/Loebl–Masbaum 类；均匀化合并项未排除 |
| E4 | 无弦环/边集表示有精确公式，但临界体积一致收敛未证 | `Resume132.md`、`CoverMix132` | L1 + L3 | 这是“未完成”，不是“不可能” |

## F. 文献审计

| # | 主张 | 证据 | 等级 | 关键限定 |
|---|---|---|---|---|
| F1 | Lou–Wu 2000 的主根投影未证；式 (115)/(118) 系数 $-8$ vs $-12$ 矛盾 | `SolutionHistory84.md` §1；`LiteratureAudit59.md` | L4 + L1 有限算符 | 未逐式复现全部投影；只核对关键断点 |
| F2 | Degang Zhang 2021 式 (16)→(17) 算符替换有反例；四阶系数 $-3$ vs $+3$ | `Historical59.lean`（`operators_differ`、`swapped_axes`、`incompatible`）、`History84.lean` | L1 + L4 | 有限维算符反例 + 级数判据；不评价作者整体工作 |
| F3 | Zhi-Dong Zhang 2007 原文以猜想提出；Perk 指出 Jordan–Wigner 对应问题 | `LiteratureAudit59.md`、`HistoricalAudit74.md` | L4 | 需读原文/评论/答复；未逐式复核后续所有论文 |
| F4 | Maddox 1952 / Das 1970 只能作输出层判否 | `LiteratureAudit59.md`、`HistoricalAudit74.md` | L4 | 未取得逐页全文；不能指定首个错误等号 |
| F5 | Regge–Zecchina、Loebl、Grassmann、扭曲四面体方程是正确表示但未完成 | `LiteratureAudit59.md` §“有精确结果的路线” | L4 | “未完成”不等于“错”；缺口是求和/重求和/全局谱 |
| F6 | 截至 2026-11-27，未发现被来源建立的均匀简单立方全温解析解 | `LiteratureAudit59.md`、`HistoricalAudit74.md` | L4 | 检索未穷尽；未公开稿/会议报告未覆盖 |

## G. 工程与元证据

| # | 主张 | 证据 | 等级 | 关键限定 |
|---|---|---|---|---|
| G1 | 第 132 轮 65 个目标、223/223 个本地模块通过 | `Verify132.log` 第 2 行 | L1/L2 | 只说明这些模块通过；不说明物理桥接 |
| G2 | 第 131 轮 83 个目标、199/199 个模块通过 | `Verify131.log` 第 2 行 | L1/L2 | 同上 |
| G3 | 364 个 checkpoint ZIP、约 794 MB，逐文件 SHA-256 回读 | 本机 `checkpoints/`（未上传） | L2 | 未上传；不在本仓库 |
| G4 | `ProofGapIndex39.md` 覆盖 81 个文件、383 行 | 文件本身 | L4（元证据） | 是索引，不是证明 |
| G5 | 会话 31h21m、87 条人类指令、19 次压缩、6.23 亿 token | `docs/PROVENANCE.md`、会话元数据 | L2 | 统计口径见该文件 |

---

## 如何使用这张表

1. **先看“主张”栏**：它是一句可独立判断真假的话。
2. **再看“等级”栏**：L1 才表示 Lean 内核检查；L2 是数值；L3 是纸面；L4 是文献。
3. **最后看“关键限定”栏**：它写的是这句话**不能**推出什么。引用时请把限定一起引用。
4. 若发现表中某行与原始文件冲突，以原始文件为准，并在 issue 中指出；这张表是索引，不是替代品。
