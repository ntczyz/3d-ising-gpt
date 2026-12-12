import Bridge156
open Finset Tile148 Pauli149 Mirror150 Bridge155 Corner155 Corner156 Real
open scoped BigOperators Matrix
noncomputable section
namespace Bridge156
variable {X : Type*} {n : ℕ}

def count (b : ℝ) (i : Axis n) : ℝ := if i.isSome then b else 1

theorem count_prod (b : ℝ) (n : ℕ) : ∏ i : Axis n, count b i = b^(2*n) := by
  rw [axis_prod,two_mul,pow_add]
  simp [count]

theorem axis_card (n : ℕ) : Fintype.card (Axis n)=2*n+1 := by simp [Axis]

theorem incoming_scale (V : X → X → ℝ) (b : ℝ) (p : Axis n → X) (i : Axis n) :
    incoming (fun x y => b*V x y) p i = count b i * incoming V p i := by
  rcases i with _|⟨s,i⟩ <;> simp [incoming,count]

theorem lattice_scale (D : X → ℝ) (V : X → X → ℝ) (a b : ℝ) (p : Field X n) :
    lattice (fun x => a*D x) (fun x y => b*V x y) p =
      a^((2*n+1)^2) * b^(4*n*(2*n+1)) * lattice D V p := by
  have eq : lattice (fun x => a*D x) (fun x y => b*V x y) p =
      (∏ i : Axis n, ∏ j : Axis n, a * count b i * count b j) * lattice D V p := by
    rw [lattice,lattice,←prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro j _
    simp only [incoming_scale]
    ring
  rw [eq]
  congr 1
  simp only [prod_mul_distrib,prod_const,card_univ,axis_card,count_prod,prod_pow]
  ring

theorem boltz (K : ℝ) (x y : Bool) : exp (K*(spin x*spin y)) =
    cosh K * (1+tanh K*(spin x*spin y)) := by
  rw [tanh_eq_sinh_div_cosh,mul_add,←mul_assoc (cosh K) (sinh K/cosh K),mul_div_cancel₀ _ (cosh_pos K).ne']
  cases x <;> cases y <;> norm_num [spin,cosh_eq,sinh_eq] <;> ring

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "U" => Config I

def within (K : ℝ) (F : Finset (I×I)) (x : U) :=
  ∏ e ∈ F, exp (K*pair x e)

def across (K : ℝ) (x y : U) :=
  ∏ i, exp (K*(spin (x i)*spin (y i)))

theorem within_eq (K : ℝ) (F : Finset (I×I)) :
    within K F = fun x => (cosh K)^F.card * plane (tanh K) F x := by
  funext x
  simp only [within,plane,pair,boltz,prod_mul_distrib,prod_const]

theorem across_eq (K : ℝ) :
    across (I:=I) K = fun x y => (2*cosh K)^Fintype.card I * V (tanh K) x y := by
  funext x y
  rw [across,V,Matrix.of_apply,←card_univ,←prod_const,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [boltz,edge]
  ring

def factor (K : ℝ) (F : Finset (I×I)) (n : ℕ) :=
  (cosh K)^(F.card*(2*n+1)^2) * (2*cosh K)^(Fintype.card I*(4*n*(2*n+1)))

theorem lattice_K (K : ℝ) (F : Finset (I×I)) (p : Field U n) :
    lattice (within K F) (across K) p =
      factor K F n * lattice (plane (tanh K) F) (V (tanh K)) p := by
  rw [within_eq,across_eq,lattice_scale,factor,←pow_mul,←pow_mul]

#print axioms lattice_scale
#print axioms lattice_K
end Bridge156
