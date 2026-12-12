# 第 153 轮阶段接续

目标仍是零场最近邻三维简单立方 Ising 模型的解析解，保留 K。前置 [Resume152](Resume152.md)、[Prefix152](Prefix152.md)。第152轮证明部分消元根 z_j 的严格亏损下界和到最终根的指数上界 U_j。

本轮要点是按建议将不接触的两块当作整体。辅助横图 B 取 m 个水平孤立点，真正三维截面 G 有 N 点。先按任意全点顺序消完 B，再消 G。每步截断 R=n+2，固定为2也行。令 x,y 分别为 B 和 B⊔G 的完整标量根。中间根严格等于 x/α_G，因为在 v⊗h_G 上所有传递均以 α_G 替代第二因子。故 x/y≤α_G≤exp(U_m)x/y，全程无目标主向量输入，m→∞ 成立。Lean [Intertwine153](Intertwine153.lean)、[Cancel153](Cancel153.lean)、[Solve153](Solve153.lean) 已独立通过。辅助孤立点保持 t=tanh K 的真实纵键。真实矩阵递推只需 N 点空间，在 R=2 情形初始 F₀(X)=X，H=(F_i(X)+F_i(tX))/2，L=(F_i(X)−F_i(tX))/2，F_{i+1}(X)=H+L²。三角表工作量 O(m²) 次矩阵运算。见 [Bridge153](Bridge153.md)。标量 x 满足 F_m(x)=1，y 由 F_m(y T_G) 在 G 上的 R 步截断标量等于1求解。

相邻两层任意有界观测 f，由 y 根的真实路径，按期望总长度归一化加权，取每次出发/到达的物理配置对。也可对目标 T 逐项乘 1+s f，再取最终标量关于 s 的零点导数，除以 f 恒 1 时导数。Tilt153、Mean153 用线性倾斜的矩阵保持真实右特征向量，得对每个转移均值为零的圆柱试函数 g，s A(g)≤U_m+2s²，|g|≤1，|s|≤1/2。Balance153、Flow153、FlowMix153 验证实际回路流平衡、条件误差转平稳联合分布误差。Kernel153 用真实 T 证明下界 P(i,j)≥π(j)/(2q^(4N))。Accuracy153、[Read153](Read153.lean) 的 read_edge、all_edges 已实编，m=2k，
    
    |A(f)−∑_{i,j} h_i T_ij h_j f_ij / α| ≤ (1+2q^(4N))(4C+2) θ^k，   |f|≤1

符号同第152轮，C=log(2aL)，θ=1−log(a)/C。误差可取 k=bN+r，q⁴ θ^b≤1，即得到不随 N 放大的界 3(4C+2) θ^r。这些步骤已完成。具体见 [Disjoint153](Disjoint153.md)。压缩标量、同阶导数商、Markov 重建至任意 ℓ≥2 层的误差与固定截面的收敛都已完成，主文件 [Solution153](Solution153.lean)，误差多乘 (2ℓ−3)。独立保真度和纯度读数见 [Words153](Words153.md)。横向极限的物理识别仍需要外部分类，没有固定维数闭式。Lean 4.8 回放 33 个当轮目标，含旧依赖共100个，438份公理报告，无警告、占位或原生捷径。复核 python Audit153.py，重放 python Replay153.py。第154轮尝试真实接触竖柱，和辅助三角式比较。

---

[上一轮](Resume152.md) · [复验说明](docs/2026-12-12.md) · [Lean 清单](Checked153.json) · [验证日志](Verified153.log) · [下一轮](Resume154.md)
