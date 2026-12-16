import Double105

/-! Finite ferromagnetic spins, not necessarily equal activities.
A singleton character at activity 1 pins a site; the same proof
controls changing a bond or releasing an arbitrary set of pins. -/
namespace Pin189
open GraphSources105 Double105 Finset
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
local notation "Ω" => V → Bool
local notation "D" => V → ℕ

def S (W : (Ω) → ℝ) (p : D) := ∑ x, chi p x * W x
def Z (W : (Ω) → ℝ) := ∑ x,W x
def addBond (W : (Ω) → ℝ) (p : D) (t : ℝ) := fun x => (1+t*chi p x)*W x
def cone (W : (Ω) → ℝ) := ∀ p, 0≤S W p
def doubled (W : (Ω) → ℝ) := ∀ q, cone (fun x => W x*W (twist x q))

theorem affine {W : (Ω) → ℝ} (h : cone W) (p : D) (s t : ℝ)
    (hs : 0≤s) (ht : 0≤t) :
    cone (fun x => (s+t*chi p x)*W x) := by
  intro q
  have m : S (fun x => (s+t*chi p x)*W x) q =
      s*S W q+t*S W (fun i => q i+p i) := by
    simp only [S,mul_sum,←sum_add_distrib,chi_mul]
    apply sum_congr rfl
    intros
    ring
  rw [m]
  exact add_nonneg (mul_nonneg hs (h _)) (mul_nonneg ht (h _))

theorem one : doubled (fun _ : Ω => (1:ℝ)) := by
  intro η p
  simp only [S,mul_one,average]
  split <;> positivity

theorem keep {W : (Ω) → ℝ} (h : doubled W) (p : D) (t : ℝ)
    (ht : 0≤t) (top : t≤1) : doubled (addBond W p t) := by
  intro q
  have e (r : D) (s : Ω) := eq_or_eq_neg_of_abs_eq (chi_abs r s)
  have m : (fun x => addBond W p t x*addBond W p t (twist x q)) =
      (fun x => (1+t^2*chi p q + t*(1+chi p q)*chi p x)*(W x*W (twist x q))) := by
    funext x
    dsimp only [addBond]
    rw [chi_twist]
    rcases e p x with u|u <;> rw [u] <;> ring
  rw [m]
  apply affine (h q) p
  · rcases e p q with u|u <;> rw [u] <;> nlinarith
  · exact mul_nonneg ht (by rcases e p q with u|u <;> rw [u] <;> norm_num)

theorem covariance {W : (Ω) → ℝ} (h : doubled W) (p q : D) :
    S W p * S W q ≤ S W (fun v => p v+q v) * Z W := by
  let f := fun (x y : Ω) => (chi p x-chi p y)*(chi q x-chi q y)*(W x*W y)
  have non : 0≤∑ x,∑ y,f x y := by
    calc
      0 ≤ ∑ η,∑ x,f x (twist x η) := by
        refine sum_nonneg ?_
        intro η _
        have u : ∑ x,f x (twist x η) =
            ((1-chi p η)*(1-chi q η))*S (fun x => W x*W (twist x η)) (fun v => p v+q v) := by
          rw [S,mul_sum]
          refine sum_congr rfl ?_
          intro x _
          dsimp only [f]
          rw [chi_twist,chi_twist,chi_mul]
          ring
        rw [u]
        have e (r : D) : chi r η≤1 := (le_abs_self _).trans_eq (chi_abs _ _)
        exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (e _)) (sub_nonneg.mpr (e _))) (h η _)
      _ = _ := by rw [sum_comm]; exact sum_congr rfl (fun x _ => Equiv.sum_comp (twist x) _)
  have sep (x y : Ω) : f x y =
      (chi (fun v => p v+q v) x*W x)*W y-(chi p x*W x)*(chi q y*W y)-
      (chi q x*W x)*(chi p y*W y)+W x*(chi (fun v => p v+q v) y*W y) := by
    dsimp only [f]; rw [chi_mul,chi_mul]; ring
  have pair (u v : (Ω) → ℝ) : (∑ x,∑ y,u x*v y)=(∑ x,u x)*(∑ y,v y) := by
    simp only [← mul_sum,← sum_mul]
  simp only [sep,sum_add_distrib,sum_sub_distrib,pair] at non
  unfold S Z
  linarith only [non]

theorem insert {W : (Ω) → ℝ} (p q : D) (t : ℝ) :
    S (addBond W q t) p=S W p+t*S W (fun v => p v+q v) ∧
    Z (addBond W q t)=Z W+t*S W q := by
  constructor
  · simp only [S,addBond,mul_sum,←sum_add_distrib,chi_mul]
    exact sum_congr rfl (by intros; ring)
  · simp only [S,Z,addBond,mul_sum,←sum_add_distrib]
    exact sum_congr rfl (by intros; ring)

theorem stronger {W : (Ω) → ℝ} (h : doubled W) (p q : D) (s t : ℝ)
    (le : s≤t) (a : 0<Z (addBond W q s)) (b : 0<Z (addBond W q t)) :
    S (addBond W q s) p / Z (addBond W q s) ≤ S (addBond W q t) p / Z (addBond W q t) := by
  rw [div_le_div_iff a b,(insert p q s).1,(insert p q t).1,(insert p q s).2,(insert p q t).2]
  have u := mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr (covariance h p q))
  linarith only [u]

#print axioms affine
#print axioms one
#print axioms keep
#print axioms covariance
#print axioms stronger
end
end Pin189
