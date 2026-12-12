# 第 152 轮接续记录

目标为均匀零场简单立方三维 Ising 模型的解析解。前置 [Resume151](Resume151.md)、[Prefix151](Prefix151.md)。

已实编 [部分消元主根的严格代价及两种上界](Prefix152.md)。第 153 轮计划取两个不接触的块 B 与 T，先消去 B。联合矩阵作用在 v⊗h_T 上时，B 的消元过程把 T 的每次出现替换为 α_T。因此中途正根恰为 z_B/α_T，结合上界有 z_B/z_{B⊗T}≤α_T≤exp(U_|B|) z_B/z_{B⊗T}，无需把 R 增大即可抵消共同误差。工作中还包括 Bridge152 的任意块重采样、Fold152 两副本比较。本轮已完成。任意周期块联合自旋重采样总变差界见 [Bridge152](Bridge152.md)。任意偶数自旋的边界偏差平方上界、逐对协方差比较的实际有限格证明见 [Fold152](Fold152.md)。部分正根的 68 份有理证书与 160 个浮点根见 [Words152](Words152.md)。Lean 4.8.0 回放目标 30 个，共 96 份含依赖，419 份公理输出，零警告，无占位和 native_decide。脚本 python Audit152.py 及 python Replay152.py。

---

[上一轮](Resume151.md) · [复验说明](docs/2026-12-12.md) · [Lean 清单](Checked152.json) · [验证日志](Verified152.log) · [下一轮](Resume153.md)
