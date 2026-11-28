# 反射半截面的矩阵支持不变性

设 \(A\) 为有限实对称半正定矩阵，\(B_i\) 是同阶实矩阵，\(w_i>0\)，满足真实矩阵等式 \(\lambda A=\sum_i w_i B_i A B_i^\mathsf T\)。定义 \(\operatorname{supp} A=(\ker A)^\perp\)。则每个 \(B_i^\mathsf T\) 保持 \(\ker A\)，每个 \(B_i\) 保持 \(\operatorname{supp}A\)。此步对 \(\lambda\) 的符号没有要求。

证明取 \(v\in\ker A\)。固定点方程的 \(v\) 二次型给 \(0=\sum_i w_i (B_i^\mathsf Tv)^\mathsf T A(B_i^\mathsf Tv)\)。每项非负，故每个二次型为零。实对称半正定矩阵满足 \(v^\mathsf TAv=0\Rightarrow Av=0\)：若存在 \(y^\mathsf TAv=z\ne0\)，令 \(s=-(y^\mathsf TAy+1)/(2z)\)，则 \((y+sv)^\mathsf TA(y+sv)=-1\)，矛盾。对偶配对 \(\langle v,B_ix\rangle=\langle B_i^\mathsf Tv,x\rangle\) 即得支持不变。

进一步，若 \(A\) 非零，且各 \(B_i^\mathsf T\) 的公共不变实线性子空间只有零空间和全空间，则 \(\ker A=0\)，\(A\) 严格正定。等价的 \(B_i\) 版本由正交补得到。由此要证明某个 Ising 半截面的 Perron 权矩阵满秩，尚须从其物理传递证明半正定性和固定点式，并核实该截面的生成矩阵没有公共真不变子空间。仅有 \(A\) 各矩阵元严格为正不足以推出全秩，例如全一矩阵。

Lean 对任意有限指标类型验证了上述两种不变性，以及带明确线性子空间不可约假设的正定推论。半正定性通过实对称与所有向量二次型非负直接表述，整个证明只依赖基础矩阵运算。[Support126.lean](Support126.lean)
