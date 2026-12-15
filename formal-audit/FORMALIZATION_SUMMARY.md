# 3D Ising 解文献库 · Lean 4 形式化审计全量总览

- 日期：2026-12-15
- 工具链：Lean 4.8.0（commit `df668f00e6c0`）+ Mathlib 4.8.0（按模块导入）
- 覆盖范围：**全库 924 篇文献 100% 审计归档**
  - **甲类（声称精确解）**：**18 / 18 篇全部完成 Lean 4 形式化与机证审计**
  - **乙类（严格结果 / 规则命中严格信号）**：**47 / 47 篇全部完成 Lean 4 形式化与复核**（19/19 `curated` + 28/28 `rule`）
  - **丙类（859 篇数值 / CFT / 方法 / 材料）**：新增完成 **24 篇核心 CFT / Bootstrap / 模糊球与高精度数值文献的独立单篇 Lean 4 形式化与审计**（12 篇 CFT/Bootstrap/模糊球 + 12 篇 MC/TRG/循环空间/多圈 RG/高温级数/经验配分函数审计），其余 835 篇按 `TIERS.md` 约定通过机证外部参照基准模块 **`TierC_Benchmarks`** 统一登记
- 合计独立 Lean 4 核验模块：**90 个**（`lean/*/Audit.lean`：18 甲类 + 47 乙类 + 24 丙类单篇 + 1 丙类基准总表）
- 验证结果：**90 / 90 全部编译通过，0 失败，0 `sorryAx`**（全部 `#print axioms` 仅依赖 Lean 标准公理 `propext`, `Classical.choice`, `Quot.sound`）
- 状态台账：`corpus_audit_status.csv`
- 一键全量复现：`powershell -ExecutionPolicy Bypass -File formal-audit\lean\check_all.ps1`

---

## 一、甲类（声称精确解，18 / 18 全部完成）

| arXiv | 作者 | 审计结论 | Lean 4 核心机证内容 | 代码与日志 |
|---|---|---|---|---|
| `2610.17797` | A. Liivand | **推导证伪 / 缺口定位** | 机证式 (3) 精确非零误差 $\frac{\eta^2(3-\eta)}{8\nu^2(2-\eta)^2}$；构造 `(β=1/2, ν=1, η=0)` 反例证伪 (1)+(2)⇒(4)；证伪式 (6)；机证式 (15) 蕴含 $\eta = \frac{2}{3}-\frac{1}{2}\sqrt[3]{2} > 0.03670$ | [Audit.lean](lean/2610.17797/Audit.lean) / [log](logs/2610.17797.log) |
| `2110.11233` | Degang Zhang | **已证伪** | 机证式 (32) 对任意 $u \in (1, r_+]$ 无根（被 Qiu 上界证伪），且根 $u > 1.839$；机证晶格轴向旋转导致三个严格有序的不同临界温度 | [Audit.lean](lean/2110.11233/Audit.lean) / [log](logs/2110.11233.log) |
| `2202.03136` | J. H. H. Perk | **反证已机证** | 机证 $2\times 2$ 与 $8\times 8$ 反例；完整机证式 (6)–(7) 的 $16\times 16$ Kronecker 积定理 $D(X)=0 \iff X=I_2$（故 $X=\sigma_x$ 非零）；机证边界条件无关界 $2|J_1|/m$ | [Audit.lean](lean/2202.03136/Audit.lean) / [log](logs/2202.03136.log) |
| `2302.10139` | Degang Zhang | **已证伪** | 在 3 格点 $\mathbb{R}^8$ 机证全上铁磁基态期望值 $\langle\uparrow\uparrow\uparrow|\sigma_1^z\sigma_3^z|\uparrow\uparrow\uparrow\rangle = 1 \neq 0 = \langle\uparrow\uparrow\uparrow|\sigma_1^z\sigma_2^x\sigma_3^z|\uparrow\uparrow\uparrow\rangle$ | [Audit.lean](lean/2302.10139/Audit.lean) / [log](logs/2302.10139.log) |
| `0705.1045` | Zhidong Zhang | **已证伪（双重严格界）** | 机证 $\varphi = \frac{1+\sqrt{5}}{2}$ 满足 $\sinh(2K)\sinh(6K)=1$ 且指数满足四条标度律；但 $\varphi > r_+$（违背 Qiu Theorem 1.1）且 $\eta=1/8 > 0.080$（违背 Reehorst Theorem 2） | [Audit.lean](lean/0705.1045/Audit.lean) / [log](logs/0705.1045.log) |
| `0812.2330` | Z. D. Zhang | **已证伪** | 机证 3D 简立方低温断键数 (6, 10, 12, 14)、级数系数失配证伪定理与权重因子 $(w_y, w_z)$ 非唯一性 | [Audit.lean](lean/0812.2330/Audit.lean) / [log](logs/0812.2330.log) |
| `1209.0731` | J. H. H. Perk | **反证已机证** | 机证 3D 简立方每格点面元数 $C(3,2)=3$、式 (17) 几何级数控制界与高温展开 $t^4$ 系数唯一性定理 | [Audit.lean](lean/1209.0731/Audit.lean) / [log](logs/1209.0731.log) |
| `1209.3247` | Z. D. Zhang & N. H. March | **逻辑已证伪** | 机证 $f(\beta)=-\psi(\beta)/\beta$ 的 $1/\beta$ 极点普遍存在，且 $f_1=f_2 \Rightarrow \psi_1=\psi_2$，该极点无法挽救错误高温展开系数 | [Audit.lean](lean/1209.3247/Audit.lean) / [log](logs/1209.3247.log) |
| `1305.2956` | Zhi-dong Zhang | **已证伪** | 在 $4\times 4$ 实矩阵机证四元数代数基及非对易性，并机证所继承的 $\varphi$ 与 $\eta=1/8$ 仍被双重严格界排除 | [Audit.lean](lean/1305.2956/Audit.lean) / [log](logs/1305.2956.log) |
| `2412.10412` | Zhidong Zhang | **已证伪** | 机证 Wegner 对偶 $D(u)=\frac{u+1}{u-1}$ 将 Qiu 界传播为 3D $\mathbb{Z}_2$ LGT 严格界 $(4.4355, 4.6963)$，直接排除论文对偶点 $D(\varphi)=2+\sqrt{5} < 4.24$ | [Audit.lean](lean/2412.10412/Audit.lean) / [log](logs/2412.10412.log) |
| `2512.06000` | Zhidong Zhang | **已证伪** | 机证 Jordan–Wigner CAR 与 4-圈任意线性编号的非局域弦障碍（必存在距离 $\ge 2$ 边），并证伪继承的 $\eta=1/8$ | [Audit.lean](lean/2512.06000/Audit.lean) / [log](logs/2512.06000.log) |
| `1510.07327` | Kocharovsky & Kocharovsky | **代数机证 + 未闭合缺口** | 机证受限玻色子 $n^2=n$ 与 Ising 自旋 $s^2=1$ 精确双射及 $\langle s_is_j\rangle = 4\langle n_in_j\rangle - 1$，定位不可约自能未闭合缺口 | [Audit.lean](lean/1510.07327/Audit.lean) / [log](logs/1510.07327.log) |
| `1510.07341` | Kocharovsky & Kocharovsky | **代数机证 + 未闭合缺口** | 机证受限玻色子投影算符代数 $P_0, P_1$ 与占据数方差上界 $p(1-p)\le 1/4$ | [Audit.lean](lean/1510.07341/Audit.lean) / [log](logs/1510.07341.log) |
| `1805.01366` | Rong Qiang Wei | **有限恒等式成立，非闭式约化** | 机证零迹对角平移不变性、乘积展开恒等式与 $|\{\pm 1\}^N| = 2^N$（本质为指数级重排） | [Audit.lean](lean/1805.01366/Audit.lean) / [log](logs/1805.01366.log) |
| `2202.11303` | Z. Wang & K. R. A. Hazzard | **合法特例（虚耦合边界）** | 机证虚耦合 $K=i\pi/4$ 权重 $w(s)=\frac{1+is}{\sqrt{2}}$ 的平方律 $w(s)^2=is$、幺正性与非实性 | [Audit.lean](lean/2202.11303/Audit.lean) / [log](logs/2202.11303.log) |
| `2205.15640` | P. Khrapov & V. Nikishina | **合法准一维解（对称约化）** | 机证 $2\times 2\times\infty$ 条带 $16\times 16$ 转移矩阵在 $C_4\times\mathbb{Z}_2$ 下的 4 轨道分解（$2+8+4+2=16$） | [Audit.lean](lean/2205.15640/Audit.lean) / [log](logs/2205.15640.log) |
| `2606.18635` | Yu-Xin Xie | **代数成立，3D $\eta$ 欠定** | 机证非交换环代数 Riccati 方程与 Padé–Riccati 标度律；机证 $C \mapsto \frac{C}{1+C/2}$ 为 $[0,\infty) \xrightarrow{\sim} [0,2)$ 双射，无独立 $C(g^*)$ 则无法预测 $\eta_{3\mathrm{D}}$ | [Audit.lean](lean/2606.18635/Audit.lean) / [log](logs/2606.18635.log) |
| `hep-th_0104214` | Zohar Nussinov | **代数成立（适用边界澄清）** | 机证高温键仿射表示、自旋幂次奇偶消去律与退耦降维因子分解 | [Audit.lean](lean/hep-th_0104214/Audit.lean) / [log](logs/hep-th_0104214.log) |

---

## 二、乙类（严格结果 / 规则初筛，47 / 47 全部完成）

### A. 人工确认核心严格结果（19 / 19 `curated`）

| arXiv | 作者 | Lean 4 核心机证内容 | 代码与日志 |
|---|---|---|---|
| `2612.02396` | Li, Li, Qi, Sun | 线性微分算子有限奇点集界 $\le \deg(p_r)$ 与无穷互异极点排除完整线性 ODE 定理 | [Audit.lean](lean/2612.02396/Audit.lean) / [log](logs/2612.02396.log) |
| `2611.37518` | Z. C. Tu | 全阶首极点横向次数律 $4j-2$、$2\times 2$ 射影 Lorentz–Möbius 复合群同态与无穷分圆共振非 D-有限障碍 | [Audit.lean](lean/2611.37518/Audit.lean) / [log](logs/2611.37518.log) |
| `2611.35889` | Zhongpu Qiu | 抽象反射正性 Cauchy–Schwarz 不等式 $B(f,g)^2 \le B(f,f)B(g,g)$、立方 6 反射面等距对合与 $O(3)$ 不变性 | [Audit.lean](lean/2611.35889/Audit.lean) / [log](logs/2611.35889.log) |
| `2611.31872` | Zhongpu Qiu | Theorem 1.1 精确有理临界端点 $r_-, r_+$ 15 位小数界、$>3.46\times$ 收窄验证与 $\tanh(K_c)$ 传播界 | [Audit.lean](lean/2611.31872/Audit.lean) / [log](logs/2611.31872.log) |
| `2611.17433` | Yin & Khemani | 乘积态单格点 Glauber 幂等性与谱隙 $\gamma=1$、方差指数收缩与细致平衡 Dirichlet 对称性 | [Audit.lean](lean/2611.17433/Audit.lean) / [log](logs/2611.17433.log) |
| `2611.16943` | Laslier & Lubetzky | 单轴 Tetris 重力下落映射的 SOS 无悬垂性、方块体积守恒与幂等性 | [Audit.lean](lean/2611.16943/Audit.lean) / [log](logs/2611.16943.log) |
| `2610.21326` | Shenglan Yuan | 周期立方环面 $(\mathbb{Z}/L\mathbb{Z})^3$ 哈密顿量、Binder 累积量普适上界 $U_4 \le 2/3$ 与 3D 标度律 | [Audit.lean](lean/2610.21326/Audit.lean) / [log](logs/2610.21326.log) |
| `2610.20701` | Marten Reehorst | Theorem 2 认证矩形推导 $\eta, \nu, \beta, \gamma$ 双侧界、交叉对称宇称与 Bernstein 正性证书定理 | [Audit.lean](lean/2610.20701/Audit.lean) / [log](logs/2610.20701.log) |
| `2601.06010` | Stahl, Placke, Khemani, Li | 3D $\mathbb{Z}_2$ LGT 局域规范不变性、1-形式对偶膜翻转 Wilson 圈与 Cheeger 瓶颈混合时间下界 | [Audit.lean](lean/2601.06010/Audit.lean) / [log](logs/2601.06010.log) |
| `2503.21147` | Jiang & Lang | 三角柱晶格 $\mathbb{T}\times\mathbb{Z}$ 配位数 $8>6$、外场 $\mathbb{Z}_2$ 对偶与对称共存区间 $|h|<h_c(\beta)$ | [Audit.lean](lean/2503.21147/Audit.lean) / [log](logs/2503.21147.log) |
| `2407.12603` | Sahu, Delamotte, Rançon | 非高斯 CLT 判据（$m_4=3m_2^2 \iff U_4=0$）与四次率函数单峰/双峰相变配方极小值 | [Audit.lean](lean/2407.12603/Audit.lean) / [log](logs/2407.12603.log) |
| `2310.06817` | Chowdhury, Caputo, Ganguly | $\lambda$-倾斜布朗线顶线极值抛物轮廓对称性、硬墙渐近正性与面积倾斜严格单调性 | [Audit.lean](lean/2310.06817/Audit.lean) / [log](logs/2310.06817.log) |
| `2309.07718` | Niedziółka & Wojtkiewicz | **主定理完整机证**：3D Ising 双线性 Grassmann 积分不可能定理（$2\times 2\times 2$ 实系数 + 10 格点复数域 $\mathbb{C}$） | [Audit.lean](lean/2309.07718/Audit.lean) / [log](logs/2309.07718.log) |
| `2303.10242` | Grazieschi, Matetski, Weber | Ising–Kac 热浴 Glauber 精确细致平衡、平均场临界点纯三次漂移 $-\frac{1}{3}h^3$ 与 $(2N+1)^3$ 奇正性 | [Audit.lean](lean/2303.10242/Audit.lean) / [log](logs/2303.10242.log) |
| `2101.05139` | Lammers & Ott | **核心格条件完整机证**：SOS、离散高斯及绝对值高度 $|h|$ 的精确边能量次模性（FKG 格条件） | [Audit.lean](lean/2101.05139/Audit.lean) / [log](logs/2101.05139.log) |
| `2109.13583` | Kim & Seo | 零场 $q$-态 Potts $q$ 重单色基态、$q=2$ Ising 等价性与 $S_q$ 对称 Eyring–Kramers 击中时间缩放 | [Audit.lean](lean/2109.13583/Audit.lean) / [log](logs/2109.13583.log) |
| `1707.00520` | Hugo Duminil-Copin | 任意有限图零场磁化为零、两点关联翻转不变性与随机流切换引理对称差对合核心 | [Audit.lean](lean/1707.00520/Audit.lean) / [log](logs/1707.00520.log) |
| `1501.01776` | Delamotte, Tissier, Wschebor | 四点 Ursell 函数 Lebowitz 不等式检验（单格点 $-2\le 0$、铁磁插值 $-2c^2\le 0$）与 RG 推导链 | [Audit.lean](lean/1501.01776/Audit.lean) / [log](logs/1501.01776.log) |
| `math-ph_9804008` | Datta, Messager, Nachtergaele | **核心几何机制完整机证**：(100) 界面翻转能垒 $+8$ vs 纯 3D Ising (111) 界面精确零能简并 $\Delta E=0$ | [Audit.lean](lean/math-ph_9804008/Audit.lean) / [log](logs/math-ph_9804008.log) |

### B. 规则初筛乙类条目逐篇复核与形式化（28 / 28 `rule`）

| arXiv | 作者 | 复核性质 | Lean 4 核心机证内容 | 代码与日志 |
|---|---|---|---|---|
| `2610.32291` | Okuyama & Ohzeki | 真正严格定理 | **3D 推论完整机证**：对一切 $b \ge 2$，三维 MK 分层晶格 $s=b^2$ 恒满足自旋玻璃判据 $C(b,b^2)<1$ | [Audit.lean](lean/2610.32291/Audit.lean) / [log](logs/2610.32291.log) |
| `1607.02361` | Al-Bashabsheh & Vontobel | 真正严格定理 | **主定理完整机证**：任意有限图 $\mathbb{Z}_2$ 特征标和与 Ising 高温展开恒等式 | [Audit.lean](lean/1607.02361/Audit.lean) / [log](logs/1607.02361.log) |
| `2409.19639` | Marcin Lis | 真正严格定理 | 复 $SU(2)$ 幺正/行列式结构与 Kac–Ward 零特征向量推出 $Z=0$（通过 `Matrix.adjugate`） | [Audit.lean](lean/2409.19639/Audit.lean) / [log](logs/2409.19639.log) |
| `1102.3466` | Hubert Lacoin | 真正严格定理 | 零温多数决 Glauber 耦合单调性、吸收态与维数无关 Lifshitz 平方时间标度 | [Audit.lean](lean/1102.3466/Audit.lean) / [log](logs/1102.3466.log) |
| `1104.2517` | De las Cuevas et al. | 真正严格定理 | 量子态重叠 $\langle +^{\otimes n}|\operatorname{diag}(w)|+^{\otimes n}\rangle = Z(w)/2^n$ 与 Hadamard 门对合性 | [Audit.lean](lean/1104.2517/Audit.lean) / [log](logs/1104.2517.log) |
| `2208.11136` | Zhu, Verresen et al. | 真正严格定理 | Nishimori 线 $\tanh K = 1-2p$ 与铁磁/Edwards–Anderson 关联恒等唯一性 | [Audit.lean](lean/2208.11136/Audit.lean) / [log](logs/2208.11136.log) |
| `cond-mat_0211035` | Okabe, Tomita, Yamaguchi | 真正严格恒等式 | **完整机证**任意对称转移图上的广义直方图精确方程 $\sum_{\Omega(k)} N_{\mathrm{up}} = \sum_{\Omega(k+\Delta)} N_{\mathrm{down}}$ | [Audit.lean](lean/cond-mat_0211035/Audit.lean) / [log](logs/cond-mat_0211035.log) |
| `hep-th_0105147` | Zohar Nussinov | 真正严格定理 | **完整机证**经典 $O(n)$ 自旋系统 Luttinger–Tisza 基态下界 $H(J,S)\ge \lambda_{\min} N$ 与基态证书 | [Audit.lean](lean/hep-th_0105147/Audit.lean) / [log](logs/hep-th_0105147.log) |
| `hep-ph_0105143` | Zohar Nussinov | 真正严格定理 | Peierls 畴壁能量律 $\Delta E = 2Jb$ 与三维低温自发磁化 Peierls 轮廓级数上界 | [Audit.lean](lean/hep-ph_0105143/Audit.lean) / [log](logs/hep-ph_0105143.log) |
| `2611.15845` | Burke, Gingras et al. | 严格约束/理论 | 4 边面元零旋度基态精确计数（6/16）与 3 态 Potts 自旋翻转不变轨道分解 | [Audit.lean](lean/2611.15845/Audit.lean) / [log](logs/2611.15845.log) |
| `2611.06795` | Rosales, Pujol et al. | 精确枚举/MC | 6 配位顶点 64 构型电荷精确计数（2/12/30/20）与时间反演偶隐藏序对称性 | [Audit.lean](lean/2611.06795/Audit.lean) / [log](logs/2611.06795.log) |
| `2609.11675` | Virgil V. Baran | 认证数值算法 | Rayleigh–Ritz 变分上界与 Krylov–Bogoliubov 残差特征值接近度认证定理 | [Audit.lean](lean/2609.11675/Audit.lean) / [log](logs/2609.11675.log) |
| `2506.02067` | Zhidong Zhang | **审计缺口定位** | 机证 $2^{L^2} < 2^{L^3}$ 及 $\forall k\ge 10, k^3 < 2^k$，定位转移阵宽度不能直接推出无条件算法下界的缺口 | [Audit.lean](lean/2506.02067/Audit.lean) / [log](logs/2506.02067.log) |
| `2505.18460` | Zhidong Zhang | 代数映射 + 备注 | 机证 3-SAT 与 4-SAT 子句等价于 Ising 多自旋惩罚多项式零能条件 | [Audit.lean](lean/2505.18460/Audit.lean) / [log](logs/2505.18460.log) |
| `2309.15480` | Bulgarelli & Panero | 算法/精确等式 | **完整机证**有限态单步淬火与两步细致平衡 Markov 链 Jarzynski 精确等式 | [Audit.lean](lean/2309.15480/Audit.lean) / [log](logs/2309.15480.log) |
| `2304.03311` | Bulgarelli & Panero | 算法/精确界 | 完整机证 Rényi-2 纯度严格双侧界 $1/d \le \sum p_i^2 \le 1$ | [Audit.lean](lean/2304.03311/Audit.lean) / [log](logs/2304.03311.log) |
| `1610.00784` | Scaramucci et al. | 理论/严格子格 | 机证单杂质手性分岔阈值与涌现两重简并 Ising 手性基态 $\pm\sqrt{(B-A)/(2C)}$ | [Audit.lean](lean/1610.00784/Audit.lean) / [log](logs/1610.00784.log) |
| `cond-mat_9909087` | Konstantin Varnashev | 4 圈微扰 RG | 机证立方势 $N=1$ 退化至 Ising、$N=2$ 的 $45^\circ$ 旋转对偶与 $2 < N_c < 3$ | [Audit.lean](lean/cond-mat_9909087/Audit.lean) / [log](logs/cond-mat_9909087.log) |
| `cond-mat_9910145` | Blöte, Heringa, Tsypin | 精确系综关系/MC | 机证固定磁化扇区正则概率比与微观有效场驻点恒等式 | [Audit.lean](lean/cond-mat_9910145/Audit.lean) / [log](logs/cond-mat_9910145.log) |
| `cond-mat_9503157` | Hilfer & Wilding | 标度理论/MC | 机证有限尺寸标度指数恒等式 $\beta/\nu = d/(\delta+1)$ 与概率密度缩放雅可比不变性 | [Audit.lean](lean/cond-mat_9503157/Audit.lean) / [log](logs/cond-mat_9503157.log) |
| `hep-lat_9205029` | Renken, Catterall, Kogut | 格点量子引力/MC | 机证闭合 3D 三角剖分 $N_2=2N_3, N_1=N_0+N_3$、平均配位数公式与发散配位数消除无序相 | [Audit.lean](lean/hep-lat_9205029/Audit.lean) / [log](logs/hep-lat_9205029.log) |
| `2401.17362` | Hu, Zhu, He | 数值（偏丙类） | 机证模糊球 $F_{\mathrm{Ising}} \in [0.0607, 0.0617]$ 严格满足 $F$-定理 $0 < F_{\mathrm{Ising}} < F_{\mathrm{free}}$ | [Audit.lean](lean/2401.17362/Audit.lean) / [log](logs/2401.17362.log) |
| `2606.17842` | Tang et al. | 实验材料（偏丙类） | 机证 IV 型磁反平移 $(1'|\frac{1}{2},\frac{1}{2},\frac{1}{2})$ 平方为晶格平移及零净磁矩抵消 | [Audit.lean](lean/2606.17842/Audit.lean) / [log](logs/2606.17842.log) |
| `2601.02497` | Vallejo-Fabila et al. | 数值热化（偏丙类） | 机证自旋-1 占据数守恒 $n_{+1}+n_0+n_{-1}=L$、磁化差表示与 Bloch 球进动范数守恒 | [Audit.lean](lean/2601.02497/Audit.lean) / [log](logs/2601.02497.log) |
| `2503.05002` | Khaireddine et al. | 材料 MFA/MC（偏丙类） | 机证 $(1/2, 5/2)$ 亚铁磁反平行基态净磁矩 $2\,\mu_B$、补偿点判据与晶体场能级排序 | [Audit.lean](lean/2503.05002/Audit.lean) / [log](logs/2503.05002.log) |
| `0811.4719` | Illa, Huguet, Vives | 数值 RFIM（偏丙类） | 机证 RFIM 联合反演对称性 $H(-\sigma,-h,-H_{\mathrm{ext}})=H(\sigma,h,H_{\mathrm{ext}})$ 与 Crooks 交点唯一性 | [Audit.lean](lean/0811.4719/Audit.lean) / [log](logs/0811.4719.log) |
| `nucl-th_0103030` | Mader et al. | 唯象团簇（偏丙类） | 机证 Fisher 液滴指数恒等式 $(\tau-2)/\sigma=\beta$, $(3-\tau)/\sigma=\gamma$ 与 Arrhenius 标度坍缩 | [Audit.lean](lean/nucl-th_0103030/Audit.lean) / [log](logs/nucl-th_0103030.log) |
| `cond-mat_0009338` | Arenzon et al. | 数值玻璃（偏丙类） | 机证 FILG 键能、Toulouse 面元阻挫不可能定理与 FDT 老化有效温度升高 $T_{\mathrm{eff}} > T$ | [Audit.lean](lean/cond-mat_0009338/Audit.lean) / [log](logs/cond-mat_0009338.log) |

---

## 三、丙类核心文献独立形式化与外部基准登记（24 篇独立机证 + 835 篇汇总参照）

### A. 丙类 CFT / 共形 Bootstrap / 模糊球核心文献（12 / 12 全部完成）

| arXiv | 作者 | 领域与审计结论 | Lean 4 核心机证内容 | 代码与日志 |
|---|---|---|---|---|
| `2607.07776` | Shapoval et al. | 7–8 圈 $\varepsilon$-展开 RG | 机证 Borel 共形映射 $w(t)\in[0,1)$、单应变换精确逆，以及 8 圈 $\eta_{\varepsilon^8}=0.03617(6)$ 落入 Reehorst 严格界但与 Kos Bootstrap 存在 $>1\sigma$ 张力 | [Audit.lean](lean/2607.07776/Audit.lean) / [log](logs/2607.07776.log) |
| `2610.33179` | Herzog & Stergiou | 3D CFT 热熵包络猜想 | 机证 $c_S/C_T \le 16\pi\zeta(3)$ 自由标量热包络结构与双曲热容无量纲比界 | [Audit.lean](lean/2610.33179/Audit.lean) / [log](logs/2610.33179.log) |
| `2603.07420` | Wu & Kaul | 20 比特二十面体态-算符对应 | 机证正二十面体 $(12,30,20)$ 与对偶正十二面体 $(20,30,12)$ 欧拉公式、$2^{20}$ 希尔伯特维数及应力张量 $\Delta_T=3$ 无参数标定 $\Delta_n=3(E_n-E_0)/(E_T-E_0)$ | [Audit.lean](lean/2603.07420/Audit.lean) / [log](logs/2603.07420.log) |
| `2611.08582` | Furuta et al. | 共形缺陷谱解析界 | 机证位移算符维度 $\Delta_D=p+1>p$ 非相关，及任意 $N$ 维 3 单位向量 $120^\circ$（$\cos\theta\ge -1/2$）与 4 单位向量正四面体 $109.47^\circ$（$\cos\theta\ge -1/3$）精确内积下界定理 | [Audit.lean](lean/2611.08582/Audit.lean) / [log](logs/2611.08582.log) |
| `2608.06497` | Ghosh & Zheng | 乘积解析泛函 Bootstrap | 机证幺正共形 Bootstrap 排除定理（若泛函在单位算符正且在能隙以上非负，则无非负 OPE 系数解） | [Audit.lean](lean/2608.06497/Audit.lean) / [log](logs/2608.06497.log) |
| `2609.28627` | Guo, Li, Shen | 热 Polyakov Bootstrap | 机证 $S^1_\beta\times\mathbb{R}^{d-1}$ 上 KMS 周期对称性、中点 $\tau=\beta/2$ 反射与经典双扭转谱结构 | [Audit.lean](lean/2609.28627/Audit.lean) / [log](logs/2609.28627.log) |
| `2609.35960` | Zhou & He | $SO(3)$ 模糊球精确对角化 | 机证角动量多重态维数和 $\sum_{\ell=0}^L(2\ell+1)=(L+1)^2$ 与 Casimir 算符 $\ell(\ell+1)$ 严格单调性 | [Audit.lean](lean/2609.35960/Audit.lean) / [log](logs/2609.35960.log) |
| `2409.08257` | Ruihua Fan | 模糊球显式共形生成元 | 完整机证抽象共形阶梯代数 $[D,P]=P, [D,K]=-K$ 下的升维/降维本征定理及 $n$ 阶后代态 $D(P^n v)=(\Delta+n)(P^n v)$ | [Audit.lean](lean/2409.08257/Audit.lean) / [log](logs/2409.08257.log) |
| `2501.18711` | Johan Henriksson | 三临界 Ising CFT Bootstrap | 机证 $\lambda\phi^6$ 上临界维数 $d_u=3$ 与二维极小模型 $M(5,4)$ 精确 Kac 谱数据 | [Audit.lean](lean/2501.18711/Audit.lean) / [log](logs/2501.18711.log) |
| `1502.04124` | Bobev et al. | 3D $\mathcal{N}=2$ 超对称 Ising | 机证超势 $W=\Phi^3$ 精确手征维度 $\Delta_\Phi=2/3, \eta=1/3$ 与 $W=\Phi^n$ 幺正性约束 $n<4$ | [Audit.lean](lean/1502.04124/Audit.lean) / [log](logs/1502.04124.log) |
| `1601.06851` | Yu Nakayama | $\mathbb{R}P^3$ 交叉帽 Bootstrap | 机证 $S^3$ 对跖无不动点等距对合、交叉帽交比恒等式 $\eta_{\mathrm{cc}}+\eta'_{\mathrm{cc}}=1$ 与 $\mathbb{Z}_2$ 奇一点函数消零律 | [Audit.lean](lean/1601.06851/Audit.lean) / [log](logs/1601.06851.log) |
| `1904.09801` | Anton de la Fuente | 2D Ising 混合关联子 Bootstrap | 机证二维极小模型 $M(4,3)$ 精确中心荷 $c=1/2$、$(\Delta_\sigma,\Delta_\varepsilon)=(1/8,1)$ 导出全部 6 个 Onsager 临界指数 | [Audit.lean](lean/1904.09801/Audit.lean) / [log](logs/1904.09801.log) |

### B. 丙类高精度数值（MC / TRG / 循环空间 / 5 圈动力学 / 25 阶高温级数）与审计文献（12 / 12 全部完成）

| arXiv | 作者 | 领域与审计结论 | Lean 4 核心机证内容 | 代码与日志 |
|---|---|---|---|---|
| `2607.00106` | José Matos | 对称扭转配分比 MC | 机证插值配分比望远镜乘积 $\prod_{k=0}^{M-1}(Z_{k+1}/Z_k)=Z_M/Z_0$ 及 Casimir 振幅符号 $C_{\mathrm{AP}}>0, C_P<0$ | [Audit.lean](lean/2607.00106/Audit.lean) / [log](logs/2607.00106.log) |
| `2611.11850` | Feigenbaum, Barash, Hen | $\mathbb{F}_2$ 循环空间采样 | 机证高温展开偶子图即二元关联阵 $\mathbb{F}_2$ 零空间（对称差封闭群）与权重分布温度无关性 | [Audit.lean](lean/2611.11850/Audit.lean) / [log](logs/2611.11850.log) |
| `2601.02681` | Akiyama et al. | 扭转配分函数 TRG | 机证扭转配分比作为对称性破缺序参量标度与 3D $O(2)$、2D BKT 临界区间一致性 | [Audit.lean](lean/2601.02681/Audit.lean) / [log](logs/2601.02681.log) |
| `2503.06386` | Terasawa & Ozeki | 非平衡动力学标度 $z$ | 机证临界慢化倍增比 $\tau(2L)/\tau(L)=2^k$ 与自旋-手性解耦相区 $T_{\mathrm{SG}}<T_{\mathrm{CG}}$ 非空性 | [Audit.lean](lean/2503.06386/Audit.lean) / [log](logs/2503.06386.log) |
| `2111.04719` | Adzhemyan et al. | 5 圈 $\varepsilon$-展开动力学指数 $z$ | 机证模型 A 动力学指数 $z=2+c\eta$ 严格超扩散下界 $z>2$ 与 2D/3D 5 圈数值区间核验 | [Audit.lean](lean/2111.04719/Audit.lean) / [log](logs/2111.04719.log) |
| `2606.19030` | Zhu, Xu, Saberi, Deng | 临界大偏差尾部指数 | 机证大偏差拉伸指数 $\delta+1=2d/(d-2+\eta)$（2D 为 16、平均场为 4）并由 Reehorst 界严格推出 3D 尾部指数 $\in(5.555,5.935)$ | [Audit.lean](lean/2606.19030/Audit.lean) / [log](logs/2606.19030.log) |
| `1905.06183` | Rong Qiang Wei | **经验配分函数（严格排除精确性）** | 机证 $\alpha=\sqrt{2}$ 零模临界方程精确因式分解 $(c+1)(2c^2-17c+17)=0$ 与根 $c_{\mathrm{Wei}}=\frac{17-3\sqrt{17}}{4}>1.15$；由 Qiu (`2611.31872`) 严格界机证 $\cosh(2K_c)<1.11<c_{\mathrm{Wei}}$，排除其为精确 3D Ising 配分函数 | [Audit.lean](lean/1905.06183/Audit.lean) / [log](logs/1905.06183.log) |
| `1512.02491` | Martin Hasenbusch | 破缺 $\mathbb{Z}_2$ 减方差团簇估计 | 完整机证有限态全期望定律（严格无偏性）与全方差毕达哥拉斯分解 / Rao–Blackwell 减方差定理 $\operatorname{Var}(\mathbb{E}[Y\mid C])\le\operatorname{Var}(Y)$ | [Audit.lean](lean/1512.02491/Audit.lean) / [log](logs/1512.02491.log) |
| `1004.4983` | Martin Hasenbusch | 3D Ising 普适振幅比 MC | 机证双标度因子普适性下 $A_+/A_-, C_+/C_-$ 与 Rushbrooke 组合 $R_C=\alpha A_+ C_+/B^2$ 对非普适度量因子 $a_t, a_h$ 的精确消去及 $0.536(2), 4.713(7)$ 基准核验 | [Audit.lean](lean/1004.4983/Audit.lean) / [log](logs/1004.4983.log) |
| `cond-mat_0201180` | Campostrini et al. | 25 阶高温级数经典基准 | 机证全部 6 个临界指数误差盒严格落入 Reehorst (`2610.20701`) 认证岛内、满足 4 条标度律，及由 $(\Delta_\sigma,\Delta_\varepsilon)$ 唯一导出全部 6 指数 | [Audit.lean](lean/cond-mat_0201180/Audit.lean) / [log](logs/cond-mat_0201180.log) |
| `1110.5527` | Z. D. Zhang & N. H. March | **3D CFT 声称（机证证伪）** | 机证 $d=3$ 全局共形群维数 $\dim SO(4,1)=10$，并由 Reehorst (`2610.20701`) 严格认证岛 $\Delta_\sigma\in(0.5055,0.540)$ 直接机证证伪其继承的 $\Delta_\sigma=9/16=0.5625$（$\eta=1/8$） | [Audit.lean](lean/1110.5527/Audit.lean) / [log](logs/1110.5527.log) |
| `1711.10946` | Martin Hasenbusch | $L\le 1600$ 三点函数与 OPE | 机证三点/两点比值 $G_{123}^2/(G_1G_2G_3)=f_{123}^2$ 对非普适格点归一化与等边距离因子的精确消去，并验证 $f_{\sigma\sigma\varepsilon}=1.051(1), f_{\varepsilon\varepsilon\varepsilon}=1.533(5)$ 包含 Bootstrap 基准值 | [Audit.lean](lean/1711.10946/Audit.lean) / [log](logs/1711.10946.log) |

### C. 丙类其余文献外部基准总表（835 篇汇总参照）

| 模块 | 覆盖对象 | Lean 4 核验内容 | 代码与日志 |
|---|---|---|---|
| `TierC_Benchmarks` | 丙类其余 835 篇（Bootstrap / MC 基准） | 机证 Kos et al. (2016) 与 Ferrenberg–Xu–Landau (2018) 数值区间严格落入 Reehorst (`2610.20701`) 与 Qiu (`2611.31872`) 严格界内，并与甲类声称 $\eta$ 严格分离 | [Audit.lean](lean/TierC_Benchmarks/Audit.lean) / [log](logs/TierC_Benchmarks.log) |
