# 第 149 轮接续记录

目标是保留均匀耦合 $K$，寻找零场、最近邻简单立方三维 Ising 模型的解析解。本轮接续[第 148 轮](Resume148.md)的反向传递，主要结果针对固定截面。

## 主线

* [Orbit149](Orbit149.md) 的两位标签在任意分叉连通二分图上完全判断反向门的可达性。从全加行不消失和纯态对称性两种方法证明，反向轨道的主增长率只涉及三个正向特征值。单横键读出哪一个取决于点数与黑点数的奇偶。每个活态对该主乘积的投影非零。分类并未让权重仅以两位闭合。
* [Pauli149](Pauli149.md) 从真实自旋传递推到任意层路径正下界，补强 148 轮，并证明物理矩阵的变换、全加行、特征方程以及反对称源的正交性。
* [Mirror149](Mirror149.md) 直接研究对称矩阵的 T Z T。适用于含奇环的任意截面，无需棋盘。两类正门、归一化的生存概率、任意步非零路径、最大性和拼接夹界均已实编。
* [OrbitInsert149](OrbitInsert149.md) 的任意多点标记、跨折面真实符号、层距差的正权筛选、固定截面无限纵深的连通相关正和。关键文件 OrbitInsert149、OrbitDouble149、OrbitGap149、OrbitProject149、OrbitConnected149、OrbitMix149、OrbitPhysical149。最后的 connected_ising 接受普通传递正归一本征对，无需预设矩阵幂收敛。150 轮继续将这个输入也构造出来。

## 平行路线

* [Fold149Orbit](Fold149Orbit.md) 独立核验正门读数、谱分级及三种主增长率。另见 [Fold149](Fold149.md) 的斜面和折叠边界。
* [Fold149Pure](Fold149Pure.md) 用纯态的非负分量和单列恢复全部分量；[Fold149Collision](Fold149Collision.md) 的双流碰撞给出了有限截面的严格谱界。换色与普通谱展开为书面步骤。
* [Tropical149](Tropical149.md) 在增长锥的反向标量 W_m 上确定最强极点与系数、同温度的 t² 反馈和全部偶谱带；[Tropical149Barrier](Tropical149Barrier.md) 排除四项关系并给出五项首幂反例；[Tropical149Next](Tropical149Next.md) 由少一阶的双缺口路径推出 W_m 到 W_{m+4} 在 ℂ(m,t) 上不满足对整个尾段成立的非零多项式关系。此结论为书面论证加分段 Lean，不排除保留新模式后的精确递推。

## 复验

用 python Replay149.py 与 python Audit149.py，Lean 4.8.0，缓存沿用第 148 轮。python Replay149.py --continue 核对输入和目标对象后续编。本轮完整重编 43 个目标和 6 个旧轮依赖，共 49 个源码，286 条公理报告，零警告。只有 Tropical149Next.lean 在第三步有限枚举用到原生判定。Verified149.log 的 SHA256 为 b2e7a0f99d56deb89fae7dd5f79f24913223f73af1f18acf7a6307a0cfe600b2。

## 150 轮起点

从任意有限截面的真实自旋矩阵构造归一正本征向量，彻底去除 connected_ising 的谱输入。其次试直接由有限深正权计算连通项，压缩高阶反馈。Fold150* 比较两副本颜色相互竞争造成的四体障碍，Tropical150* 研究少一阶极点动态规划，Mirror150* 探索多次位移差与反例。

---

[上一轮](Resume148.md) · [复验说明](docs/2026-12-12.md) · [Lean 清单](Checked149.json) · [验证日志](Verified149.log) · [下一轮](Resume150.md)
