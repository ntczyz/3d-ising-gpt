# 专栏中的指数公式与 410 个原始目标

核对 [有外场简立方三维 Ising model](https://zhuanlan.zhihu.com/p/2117602009205446045) 的公式和 [固定提交 74685f8](https://github.com/NERV-WMY/ising-cubic-critical-lean/tree/74685f88775d08567d51a38a58a4c99a93553831)。代码部分依据固定源码、Lean 实际输出和空内核重放。[ColumnTypes.txt](evidence/ColumnTypes.txt) 收录与此表对应的 42 个直接目标的真实类型及源码位置。下文省略 Cubic 前缀。

本页按原作者的固定提交说明每个公式的假设。[正场能量与外层极限判据](Energy.md)和[临界等温指数](Patch229.md)是后续的独立补证，单独列出。原文的收敛判据和补证的存在性结论分别计数。

## 怎样读进度

HasPower g a 表示在 t 从正侧趋于零时，g 最终严格为正而且 log(g(t))/log t 趋于 a。这个定义不要求存在非零有限振幅。各判据量化的是任意给定的候选实数，等价式本身不提供收敛。代码中的 onset 是无量纲临界耦合 Kc。onset_bounds 和 onset_pressure_integral 不需要外部假设，分别给 Kc ∈ [1/6,1] 和积分极限。onset_adjacent_sums 可对照相邻两阶压强的展开形式。

## u 和 b

- **u 的斜率判据。** 对任意 K≥0，令 j=n+1，h=exp(−j)，M=1+⌈24/h²⌉。Resolution.lean 的 probe 是 [S_M(K,h)−S_M(K,0)]/h，Isotherm.lean 的 deltaSamples K n 等于 log(probe)/log h。delta_sample_control 还保证该处探针严格正。因此专栏中对压强差取的 −log(差)/j 就是 1+deltaSamples K n。此处的加一来自除以 h，不能遗漏。对于每个候选 a，delta_criterion 把该序列对 a 的窗口判据等价于场右导数的 HasPower a。pressure_power_iff 把它等价于压强增量的 HasPower (1+a)。analytic_delta 另外给两条平滑包络检验。它们没有断言 Kc 处一定存在某个 a 满足检验。
- **b 的四差。** 给定 K>0 与任意实 h，t=exp(−m)，M=1+⌈6/t²⌉。四差为 [S_M(K+t,h)−S_M(K,h)−S_M(K+t,0)+S_M(K,0)]/t。它是两项 energyProbe 之差。energyProbe_limit 与 energySeries_eq 证明每项内极限为对应的 K 右导数。二者之差就是 energyGain K h。对 h≥0，rightEnergy_zero_le 给出这项增量非负。内极限成立并不自行保证严格正性。
- **b 的外极限。** energy_criterion 对任意 K>0 和候选 b，还要求 h→0⁺ 时 energyGain K h 最终严格为正，然后将 HasPower (energyGain K) b 等价于完整正实尺度上的 scaleAgreeAt。pressure_energy_criterion 对任意 K>0 和 a,b 在同一正性假设下合并两种检验。专栏给的外层只有 h=exp(−j) 的网格。全尺度极限可推出网格极限。反向可用 tendsto_log_ratio_iff_exp_neg_nat，但这条引理显式要求正半轴单调不减及处处正。410 项里没有直接得到外层 b 收敛的定理。不能把这个 b 与 beta_exists 局部使用的绑定变量 b 视为同一数。

## 六条公式到底验证了哪些

下表的 P 代表压强增量，E 代表能量增量。原始 Scaling.lean 对任意实函数 P,E,h 以及相关可观测量成立。要得到物理命题，需要把它们指定为对应的格点函数并满足全部条件。

设 L 为共同前提 HasPower P u、HasPower E b、h(t)→0⁺、b<u、ThermalMatch P E h。最后一项要求 log t/log h(t) 与 P、E 在 h(t) 的两个对数斜率之差趋于一致。M(g,A,B) 即 Matches P h g A B，要求 g 最终正且 log g(t)/log h(t) 与 A·powerIndex P (h(t))+B 的差趋零。

| 指数 | 原 410 中的直接命题和条件 | 能确认的结论 |
|---|---|---|
| δ | pressure_power_iff、delta_criterion 对任意 K≥0 与任意 a 成立 | u=1+a 时右导数幂次为 a。若 u>1，则按定义 δ=1/(u−1)。尚需先证明极限 |
| ν | thermal_indices 使用 L 和三项 M(ξ,−1/3,0)、M(m,1,−1)、M(χ,1,−2) | ξ 的对数幂次是 −u/[3(u−b)]。单独用 thermal_match_power 时只需第一项匹配 |
| β | 同一个 thermal_indices。独立的 beta_exists、beta_unique、beta_log_limit、beta_critical_formulas 不用 L | 标度公式 (u−1)/(u−b) 有条件。独立路线已给出有序侧对数磁化指数存在且唯一，1/4<β≤1/2，并有有理数列收敛到它 |
| γ | thermal_indices 或单项 thermal_match_power 需要对应匹配。另有 gamma_criterion | χ 的对数幂次为 −(2−u)/(u−b) 是有条件结论。Kc 处的逆响应收敛判据可用 subcritical_response 补齐正性前提，尚无判据收敛证明 |
| η | eta_from_matches 量化任意 P,h,g，需 HasPower P u、u>0、h(t)→0⁺、M(t,1/3,0)、M(g,2,−2) | 得到 g 的对数幂次为 1+(5−6/u)。把它写成 1+η 还需 g 确为相应尺度的二点函数。这里没有用 b |
| α | heat_from_match 需 L 及 M(t²C(t),1,0)。alpha_criterion 另量化任意温度路径 k(t) 与实数 α | 标度式为 2−u/(u−b)。单独的热容判据需沿路径最终有 k(t)>0、零场压强在 k(t) 处二阶连续可微及热容为正，未证明临界两侧指数相等 |

gamma_criterion 的对象取为 inverseResponse(Kc−t) 的倒数。以 invSeries_eq_susceptibility 进一步识别成压强二阶场导数时，后者的条件为 K≥0、场方向在零处二阶连续可微和导数定义的磁化率严格为正。magDrop_sum 和 magSeries_eq 则对每个 K≥0 给自发磁化的望远镜公式。函数有表达式与对数临界指数存在是分立的结论。

## 固定来源

可直接查阅 [热力学判据](https://github.com/NERV-WMY/ising-cubic-critical-lean/blob/74685f88775d08567d51a38a58a4c99a93553831/Critical.lean#L44-L65)、[能量右导数](https://github.com/NERV-WMY/ising-cubic-critical-lean/blob/74685f88775d08567d51a38a58a4c99a93553831/Critical/Energy.lean#L61-L108)、[标度匹配](https://github.com/NERV-WMY/ising-cubic-critical-lean/blob/74685f88775d08567d51a38a58a4c99a93553831/Critical/Scaling.lean#L15-L80)、[临界阈值无条件版本](https://github.com/NERV-WMY/ising-cubic-critical-lean/blob/74685f88775d08567d51a38a58a4c99a93553831/Switch/Point.lean#L14-L37) 和 [磁化指数联合公式](https://github.com/NERV-WMY/ising-cubic-critical-lean/blob/74685f88775d08567d51a38a58a4c99a93553831/Spectrum/Integrated.lean#L9-L21)。
