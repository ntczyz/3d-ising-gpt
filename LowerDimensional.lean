import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

namespace LowerDimensional
open scoped BigOperators
open Finset

def spin (a : Bool) : ℝ := if a then 1 else -1
def triple (a b c : Bool) := spin a + spin b + spin c
def tri (a b c : Bool) := spin a * spin b + spin b * spin c + spin c * spin a

private theorem types (a b c : Bool) :
    ((triple a b c = 3 ∨ triple a b c = -3) ∧ tri a b c = 3) ∨
    ((triple a b c = 1 ∨ triple a b c = -1) ∧ tri a b c = -1) := by
  cases a <;> cases b <;> cases c <;> norm_num [triple,tri,spin]

noncomputable def logStar (x : ℝ) := Real.log (2*Real.cosh x)
noncomputable def J (h : ℝ) := (logStar (3*h)-logStar h)/4
noncomputable def logA (h : ℝ) := logStar h + J h

private theorem logStar_neg (x : ℝ) : logStar (-x) = logStar x := by simp [logStar]

-- Eliminate one site between neighboring diagonal planes.
theorem star_triangle (h : ℝ) (a b c : Bool) :
    logStar (h*triple a b c) = logA h + J h * tri a b c := by
  rcases types a b c with ⟨hs,he⟩|⟨hs,he⟩
  · rcases hs with hs|hs <;> rw [hs,he]
    · rw [mul_comm h]
      unfold logA J
      ring
    · rw [show h*(-3) = -(3*h) by ring, logStar_neg]
      unfold logA J
      ring
  · rcases hs with hs|hs <;> rw [hs,he] <;> simp [logA, logStar_neg]

section Torus
variable {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G]

def triE (s : G → Bool) (a b : G) := ∑ i, tri (s i) (s (i+a)) (s (i+b))
def bond (s : G → Bool) (a b : G) := ∑ i, spin (s (i+a)) * spin (s (i+b))

private theorem bond_shift (s : G → Bool) (a b k : G) :
    bond s (k+a) (k+b) = bond s a b := by
  unfold bond
  have h := Equiv.sum_comp (Equiv.addRight k) (fun i => spin (s (i+a)) * spin (s (i+b)))
  change (∑ i, spin (s (i+k+a))*spin (s (i+k+b))) = _ at h
  simpa only [add_assoc] using h

private theorem bond_comm (s : G → Bool) (a b : G) : bond s a b = bond s b a := by
  unfold bond
  apply sum_congr rfl
  intro i _
  exact mul_comm _ _

private theorem triE_eq (s : G → Bool) (a b : G) :
    triE s a b = bond s 0 a + bond s a b + bond s b 0 := by
  simp [triE,bond,tri,Finset.sum_add_distrib]

theorem turned_triangles (s : G → Bool) (a b : G) : triE s (-a) (-b) = triE s a b := by
  rw [triE_eq, triE_eq]
  have ha : bond s 0 (-a) = bond s 0 a := by
    calc
      bond s 0 (-a) = bond s a 0 := by simpa using (bond_shift s 0 (-a) a).symm
      _ = _ := bond_comm _ _ _
  have hb : bond s (-b) 0 = bond s b 0 := by
    calc
      bond s (-b) 0 = bond s 0 b := by simpa using (bond_shift s (-b) 0 b).symm
      _ = _ := bond_comm _ _ _
  have hab : bond s (-a) (-b) = bond s a b := by
    calc
      bond s (-a) (-b) = bond s b a := by
        have q := (bond_shift s (-a) (-b) (a+b)).symm
        rw [show a+b+ -a = b by abel, show a+b+ -b = a by abel] at q
        exact q
      _ = _ := bond_comm _ _ _
  rw [ha,hb,hab]

noncomputable def kernel (h : ℝ) (a b : G) (s t : G → Bool) :=
  Real.exp (∑ i, h * triple (s i) (s (i+a)) (s (i+b)) * spin (t i))

theorem row_sum (h : ℝ) (a b : G) (s : G → Bool) :
    ∑ t, kernel h a b s t = Real.exp ((Fintype.card G:ℝ)*logA h + J h*triE s a b) := by
  let localField (i : G) := h * triple (s i) (s (i+a)) (s (i+b))
  have eq := Finset.sum_prod_piFinset (univ : Finset Bool)
    (fun i (t : Bool) => Real.exp (localField i * spin t))
  simp only [Fintype.piFinset_univ] at eq
  have localSum (i : G) : (∑ t : Bool, Real.exp (localField i * spin t)) =
      Real.exp (logA h + J h * tri (s i) (s (i+a)) (s (i+b))) := by
    rw [← star_triangle]
    change _ = Real.exp (Real.log (2*Real.cosh (localField i)))
    rw [Real.exp_log (mul_pos (by norm_num) (Real.cosh_pos _)), Fintype.sum_bool]
    simp [spin,Real.cosh_eq]
    ring
  calc
    ∑ t, kernel h a b s t = ∑ t : G → Bool, ∏ i, Real.exp (localField i * spin (t i)) := by
      simp [kernel,localField,Real.exp_sum]
    _ = ∏ i, ∑ t : Bool, Real.exp (localField i * spin t) := eq
    _ = ∏ i, Real.exp (logA h + J h * tri (s i) (s (i+a)) (s (i+b))) := by
      simp only [localSum]
    _ = _ := by
      rw [← Real.exp_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp [triE]

private theorem mix_shift (s t : G → Bool) (a : G) :
    (∑ i, spin (s (i+a))*spin (t i)) = ∑ i, spin (t (i+ -a))*spin (s i) := by
  have h := Equiv.sum_comp (Equiv.addRight a) (fun i => spin (t (i+ -a))*spin (s i))
  change (∑ i, spin (t (i+a+ -a))*spin (s (i+a))) = _ at h
  simp only [add_neg_cancel_right] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem turn_kernel (h : ℝ) (a b : G) (s t : G → Bool) :
    kernel h a b s t = kernel h (-a) (-b) t s := by
  unfold kernel
  congr 1
  simp only [triple, mul_assoc, add_mul, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [mix_shift s t a, mix_shift s t b]
  congr 3
  apply sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem row_eq_col (h : ℝ) (a b : G) (s : G → Bool) :
    ∑ t, kernel h a b s t = ∑ t, kernel h a b t s := by
  calc
    _ = Real.exp ((Fintype.card G:ℝ)*logA h + J h*triE s a b) := row_sum _ _ _ _
    _ = ∑ t, kernel h (-a) (-b) s t := by rw [row_sum,turned_triangles]
    _ = _ := by
      apply sum_congr rfl
      intro t _
      exact (turn_kernel h a b t s).symm
end Torus

-- The triangular same-sublattice second neighbor correlation of an
-- isotropic honeycomb layer follows from its nearest-neighbor energy.
theorem honey_star_energy (h : ℝ) (a b c : Bool) :
    4 * (triple a b c * Real.tanh (h*triple a b c)) =
      3 * Real.tanh (3*h) + 3 * Real.tanh h +
      (3 * Real.tanh (3*h) - Real.tanh h) * tri a b c := by
  rcases types a b c with ⟨hs,he⟩|⟨hs,he⟩
  all_goals rcases hs with hs|hs <;> rw [hs,he] <;>
    simp [show h*3 = 3*h by ring, show h*(-3) = -(3*h) by ring] <;> ring

theorem pair_from_energy (t u c1 c2 : ℝ) (hne : 3*u-t ≠ 0)
    (star : 12*c1=3*u+3*t+(3*u-t)*(3*c2)) : c2=(4*c1-u-t)/(3*u-t) := by
  apply (eq_div_iff hne).mpr
  linarith only [star]

-- When only one of the three tilted directions is kept, a spin
-- transfer has the constant row sum of an ordinary Ising chain.
theorem one_direction (h : ℝ) (a : Bool) :
    (∑ b : Bool, Real.exp (h*spin a*spin b)) = 2*Real.cosh h := by
  rw [Fintype.sum_bool]
  cases a <;> simp [spin,Real.cosh_eq] <;> ring

-- Two directions leave zigzag chains in each honeycomb double layer.
-- Their marginal on a diagonal plane is a one-dimensional Ising chain.
noncomputable def chainJ (h : ℝ) := (logStar (2*h)-logStar 0)/2

theorem zigzag (h : ℝ) (a b : Bool) :
    logStar (h*(spin a+spin b)) =
    logStar 0 + chainJ h + chainJ h * (spin a*spin b) := by
  cases a <;> cases b <;> norm_num [spin,chainJ]
  all_goals ring_nf
  all_goals simp [logStar_neg]

-- Apply Cauchy-Schwarz to the two alternating systems of disjoint
-- tilted honeycomb double layers. A translation exchanges them.
theorem alternating_upper {S : Type} [Fintype S] (A B : S → ℝ)
    (equal_norm : ∑ s, A s ^ 2 = ∑ s, B s ^ 2) :
    (∑ s, A s*B s) ≤ ∑ s, A s ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ A B
  rw [← equal_norm] at h
  have hn : (0:ℝ) ≤ ∑ s, A s ^ 2 := Finset.sum_nonneg (fun s _ => sq_nonneg _)
  by_contra! bad
  nlinarith [mul_pos (sub_pos.mpr bad) (show 0 < (∑ s, A s*B s) + ∑ s, A s^2 by linarith)]

-- In a conflict graph of allowed paths, each occupied path blocks
-- at most D potential insertions, including itself.  balance is the
-- occupied / insertable bijection at activity w.
theorem packing_occupancy (D M w occ available : ℝ) (hw : 0≤w)
    (hD : 0≤D) (cover : M-D*occ ≤ available) (balance : occ=w*available) :
    M*w/(1+D*w) ≤ occ := by
  apply (div_le_iff (show 0<1+D*w by positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left cover hw, balance]

-- Local honeycomb geometry. A path key is its center and the ordered
-- pair of indices of its two distinct neighbors (the lesser index first).
abbrev HoneySite := Bool × Int × Int
abbrev PathKey := HoneySite × Nat × Nat
def neighbors : HoneySite → List HoneySite
  | (false,x,y) => [(true,x,y),(true,x+1,y),(true,x,y+1)]
  | (true,x,y) => [(false,x,y),(false,x-1,y),(false,x,y-1)]

def pairs : List (Nat × Nat) := [(0,1),(0,2),(1,2)]
def pathVertices (c : HoneySite) (ij : Nat × Nat) :=
  [c, (neighbors c).getD ij.1 c, (neighbors c).getD ij.2 c]

def pathsTouching (v : HoneySite) : List PathKey :=
  (v :: neighbors v).bind (fun c => (pairs.filter
    (fun ij => (pathVertices c ij).contains v)).map (fun ij => (c,ij)))

def conflicts (c : HoneySite) (ij : Nat × Nat) :=
  ((pathVertices c ij).bind pathsTouching).eraseDups

-- Translation moves an arbitrary center to (0,0); check every choice
-- of sublattice and orientation at that center, including the path itself.
theorem conflicts_per_path : [false,true].all (fun side => pairs.all
    (fun ij => (conflicts (side,0,0) ij).length == 19)) = true := by decide

#print axioms conflicts_per_path
#print axioms one_direction
#print axioms zigzag
#print axioms alternating_upper
#print axioms packing_occupancy
#print axioms row_eq_col
#print axioms honey_star_energy

/-!
## 从严格二维解构造三维压力下界

取有限周期截面，每张斜面有 N 个格点，h=x+y+z，纵向有偶数 H 层。
沿三个正坐标方向前进一步都使 h 增加 1。先只保留第 0→1、2→3、…
界面的全部键，系统分解为 H/2 个互不相交的二维蜂窝双层。每个双层有
2N 个自旋、3N 条键。另 H/2 个界面共有 3NH/2 条缺键。取周期大于
局部路径直径后再取热力学极限，排除小周期多重边对下列局部计数的影响。
记 h₀(K) 为蜂窝模型的每点无量纲压力，t=tanh K，K≥0。

对每条补入的键使用 exp(K σ_u σ_v)=cosh K(1+t σ_u σ_v)，在相互
独立的已保留双层分布中展开。除原压力和通用的 (3/2)log cosh K 外，
得到缺键子集在已保留蜂窝系统中的自旋矩乘以 t 的相应幂。零场铁磁
GKS 第一不等式保证这些项均非负，可以只取下述子集。

在一个缺键蜂窝界面上，选取一族两两顶点不交的两步路径。它们的边集
唯一决定这族路径：以选中的边为边、其端点为顶点所成的图，其每个
连通分量恰好是一个两步路径。即使两条路径几何上相邻，连接它们的键
没有被选择，也不会合并分量。不同缺键界面的边集也互不相交。因此，
独立集之和不会重复计算同一个高温展开项。

每条选中路径的中心自旋出现两次，乘积等于 1；两个端点在同一张斜面，
是已保留蜂窝双层中的同子晶格第二邻居。记其相关为 c₂。由 GKS 第二
不等式，多个此类端点对的自旋乘积的期望至少为各自期望的乘积。这个
结论在同一个已保留双层同时收到来自上下两个缺键界面的端点对时仍成立。
因此每条路径给出至少 w=t²c₂ 的活动度，配分函数得到各缺键界面的
硬核路径气体配分函数之积作为因子下界。已保留双层的三角格边缘分布
给 c₂=p′_△(J(K))/3，其中三角格每点有三条不重复的键。也可用
honey_star_energy 与 pair_from_energy 由蜂窝能量求出同一 c₂。

每个缺键界面有 2N 个可选中心，每个中心有 3 个邻居，有 3 种端点对，
故候选路径总数为 M=6N。按三维总格点数归一化，候选路径密度为 3。
每个顶点属于 9 条路径：以该点为中心有 3 条，以它为端点有 3·2 条。
一条三点路径的闭冲突邻域于是最多有 27 条路径。精确计数为 19：
相邻两点共同属于 4 条路径，两个非邻端点共同属于 1 条路径（蜂窝格
没有四边环），包含三个点的路径也只有 1 条，故 3·9−4−4−1+1=19。
conflicts_per_path 核验了两个子晶格、三个路径方向的局部计数。

令 D=19，Ξ(w) 为路径独立集气体的有限配分函数。在任一包含 k 条路径
的独立集中，至少有 M−Dk 条未被占据的路径可供插入。按“独立集与
选定可插入路径 ↔ 增广后的独立集与选定已占据路径”作双射，在权重
w^k 下得到 E[k]=w E[可插数]。packing_occupancy 给出
E[k]≥Mw/(1+Dw)。用 d log Ξ/dw=E[k]/w 自 0 积分，得
log Ξ(w)≥(M/D)log(1+Dw)。w=0 时由 Ξ(0)=1 得等号。
合并上述归一化因子即得严格界

p₃(K) ≥ h₀(K)+(3/2)log cosh K+(3/19)log(1+19 tanh²K c₂(K)).

c₂=t²+O(t⁴)，来自唯一的两步最短路径；蜂窝格的最短环有六条边。
因此最后一项在高温展开中的首项为 3t⁴，恰好恢复三维简单立方格
每点三个基本正方形的贡献。另一个对所有 K 成立的下界是把所有候选
中心限制为缺键界面的一侧，每个中心独立选零条或两条键，放宽不同
中心路径之间的顶点相交限制。中心所在侧的边互不重叠，故选取仍唯一；
GKS 第二不等式仍适用。这时补正项是 (1/2)log(1+3w)。
这两个下界可取较大者。

以上组合双射、GKS、积分和热力学极限是数学证明。本文件的 Lean
定理逐项验证了星三角与锯齿链恒等式、有限周期截面的行列和、蜂窝
局部能量公式、交替双层 Cauchy–Schwarz 不等式、冲突计数及占据率
的代数推论。
-/
end LowerDimensional







