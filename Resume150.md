# 第 150 轮接续记录

接续[第 149 轮](Resume149.md)的[反向轨道](Orbit149.md)和[多点插入](OrbitInsert149.md)，保留温参 $K$。

## 本轮主要结果

* Perron150.lean、Rayleigh150.lean、IsingPair150.lean 在有限实矩阵上从变分极值构造正归一主本征对，并在物理传递矩阵上完成唯一性。IsingPair150.all_moments 直接从模型参数存在唯一正归一本征对，给任意两层自旋乘积的非负连通相关公式，无需作为输入假定谱收敛或本征对。[TraceLimit150](TraceLimit150.lean) 与 [Covariance150](Covariance150.lean) 的 no_input 已把相关函数完全改写成不含主向量的回路极限。
* 逐点首次回返。M=T=H V H，V 的竖边除以 2cosh K，q=e^K，t=tanh K。任意格点顺序，A=zT。每次限制当前位置为 +，P=命中对角投影，Q=I−P。新 A=∑_{j=0}^{R−1} P(AQ)^j A P，嵌入步数截止 R≥2。最后只读全正对角元 F_R(z)。令 D 为最大度，δ=1−1/(1+q^{2(D+2)})，主值 α。ReturnSpectral150.lean 的 Return150.solve 证明 F_R 有唯一正根 z_R 且 1≤α z_R≤1/(1−δ^{R−1})，1/z_R→α。总量误差界与横向点数 N 无关。仍有初始 2^N 个状态，高度截断换成嵌入步数截断。每点消元由已有两幂项实现，即使 R=2 也能给单位格点 log 误差 O_K(1/N)，不解决横向有限尺寸效应。
* 关键是沿用最初主向量 h 的限制，稳定比值从每个端点传递到截断后。若 A h≥Lh，A P h≥(1−δ)A h，则 D_k=∑_{j<k}(AQ)^j AP h≥(1−δ^k)A h。取 (1−δ^{R−1})L≥1，得到 D_R≥A h。可沿任意顺序反复用同一 L。上界侧 Ah≤h 也保持。主文件 Return150、ReturnLower150、ReturnChain150、ReturnTest150、ReturnRoot150、ReturnSpectral150，需 Mirror150Renew、Stable、Trunc、Physical。
* 平行工作 Fold150* 做四体竞争与任意阶梳树障碍及截断的强化、数值核对。Mirror150* 做双侧首次回返、反例及锚点改进。Tropical150* 研究反向增长锥次强 Laurent 项的双缺口。
* 进度见 [Return150.md](Return150.md)。本轮 28 个 Lean 目标、含依赖 61 个文件全通过，288 条公理报告，零警告。只有 Mirror150Gap 的有限反例使用原生判定。Replay150.py、Audit150.py、Checked150.json 和 Verified150.log 提供追溯。另见 [Fold150Return](Fold150Return.md)、[Mirror150Anchor](Mirror150Anchor.md)、[Fold150](Fold150.md)、[Fold150Overlap](Fold150Overlap.md)、[Mirror150](Mirror150.md)、[Tropical150](Tropical150.md)。

---

[上一轮](Resume149.md) · [复验说明](docs/2026-12-12.md) · [Lean 清单](Checked150.json) · [验证日志](Verified150.log) · [下一轮](Resume151.md)
