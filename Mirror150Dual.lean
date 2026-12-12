import Mirror150Physical
open scoped BigOperators Matrix
open Finset Tile148 Pauli149 Mirror149
noncomputable section
namespace Mirror150
variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev Twin (I : Type*) := Config I × Config I

def basis (I : Type*) [Fintype I] [DecidableEq I] : Matrix (Label I) (Twin I) ℝ :=
  Matrix.of fun u x => Z u x.1 x.2

def tensor (M : Mat I) : Sq (Twin I) :=
  Matrix.of fun x y => M x.1 y.1 * M x.2 y.2

def labelTest (p : Config I → Bool) (u : Label I) := p u.2
def twinTest (p : Config I → Bool) (x : Twin I) := p (Tile148.flip x.1 x.2)

theorem gate_map (p : Config I → Bool) :
    gate (labelTest p) * basis I = basis I * gate (twinTest p) := by
  ext u x
  simp only [gate,Matrix.diagonal_mul,Matrix.mul_diagonal,basis,Matrix.of_apply,
    Z,word,labelTest,twinTest]
  by_cases h : Tile148.flip u.2 x.1=x.2
  · have z : Tile148.flip x.1 x.2=u.2 := by
      rw [←h,flipped_args u.2 x.1,flip_twice]
    simp only [z,mul_comm]
  simp [h]

theorem transfer_map {M : Mat I} {K : Kernel I} (h : acts M M K) (sym : Mᵀ=M) :
    K * basis I = basis I * tensor M := by
  ext u x
  have e := congrArg (fun X : Mat I => X x.1 x.2) (h u)
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at e
  simp only [Matrix.mul_apply,basis,tensor,Matrix.of_apply]
  rw [←e,Fintype.sum_prod_type]
  simp only [Matrix.mul_apply,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro z _
  have s : M x.1 y = M y x.1 := congrArg (fun X : Mat I => X y x.1) sym
  rw [s]
  ring

theorem double_map (t q : ℝ) (hq : 0<q) (E : Finset (I × I)) :
    raw t q E * basis I = basis I * tensor (T t q E) :=
  transfer_map (Mirror149.physical t q hq E) (symmetric t q E)

theorem first_map {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A : Sq α} {B : Sq β} {C : Matrix α β ℝ} {p : α → Bool} {q : β → Bool}
    (h : A * C = C * B) (s : gate p * C = C * gate q) (n : ℕ) :
    first A p n * C = C * first B q n := by
  have u : gate (off p) * C = C * gate (off q) := by
    rw [show gate (off p) = 1 - gate p from eq_sub_of_add_eq' (partition p),
        show gate (off q) = 1 - gate q from eq_sub_of_add_eq' (partition q)]
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,s]
  have chain {M N : Sq α} {U V : Sq β} (d : M*C=C*U) (e : N*C=C*V) :
      (M*N)*C=C*(U*V) := by
    rw [Matrix.mul_assoc,e,←Matrix.mul_assoc,d,Matrix.mul_assoc]
  have v : (A * gate (off p))^n * C = C * (B * gate (off q))^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,pow_succ]
      exact chain ih (chain h u)
  exact chain (chain (chain s v) h) s

theorem trunc_map {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A : Sq α} {B : Sq β} {C : Matrix α β ℝ} {p : α → Bool} {q : β → Bool}
    (h : A * C = C * B) (s : gate p * C = C * gate q) (n : ℕ) :
    trunc A p n * C = C * trunc B q n := by
  simp only [trunc,Matrix.sum_mul,Matrix.mul_sum,first_map h s]

def flipFirst (i : I) (x : Twin I) : Twin I := (changeAt i x.1,x.2)
theorem twin_change (i : I) : Function.Involutive (flipFirst i) := by
  intro x
  change (changeAt i (changeAt i x.1),x.2) = x
  rw [change_twice i x.1]

theorem twin_pin (i : I) (x : Twin I) :
    twinTest (pin i) (flipFirst i x) = !(twinTest (pin i) x) := by
  cases h : x.1 i <;> simp [twinTest,pin,flipFirst,changeAt,Tile148.flip,mask,h]

theorem twin_stable {M : Mat I} {i : I} {c : ℝ} (a : Stable M (changeAt i) c) :
    Stable (tensor M) (flipFirst i) c where
  pos x y := mul_nonneg (a.pos _ _) (a.pos _ _)
  right x y := by
    simp only [tensor,flipFirst,Matrix.of_apply,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (a.right _ _) (a.pos _ _)
  left x y := by
    simp only [tensor,flipFirst,Matrix.of_apply,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (a.left _ _) (a.pos _ _)

#print axioms gate_map
#print axioms double_map
#print axioms trunc_map
#print axioms twin_stable
end Mirror150
