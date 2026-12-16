import Atoms190
import Mathlib.Tactic.FieldSimp

/-! Actual heat-bath and polynomial update probabilities as special
cases of the single-tag expansion over arbitrary finite histories. -/
namespace Heat190
open Order190 Dynamics190 Flip190 Tag190 Atoms190 Finset
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V]
local notation "Ω" => V → Bool

def w (q : ℝ) (S : Finset V) (σ : Ω) := q^(S.filter fun j => σ j≠true).card
def heat (q : ℝ) (S : Finset V) (σ : Ω) :=
  w q S σ / (w q S σ + w q S (reverseSpin σ))

variable {q : ℝ}
theorem revrev (σ : Ω) : reverseSpin (reverseSpin σ)=σ := by
  funext i
  simp [reverseSpin]

theorem upwards (hq : 0<q) (ht : q≤1) (S : Finset V) : rising (w q S) := by
  intro σ τ h
  apply pow_le_pow_of_le_one hq.le ht
  apply card_le_card
  intro i hi
  obtain ⟨m,b⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨m,fun a => b (h i a)⟩

theorem positive (hq : 0<q) (S : Finset V) (σ : Ω) : 0 < w q S σ := by
  unfold w
  exact pow_pos hq _

theorem regular_heat (hq : 0<q) (ht : q≤1) (N : V → Finset V) :
    regular (fun i => heat q (N i)) := by
  refine ⟨?_,?_,?_⟩
  · intro i σ
    have x := positive hq (N i) σ
    have y := positive hq (N i) (reverseSpin σ)
    dsimp only [heat]
    exact ⟨(div_pos x (add_pos x y)).le,(div_le_one (add_pos x y)).mpr (le_add_of_nonneg_right y.le)⟩
  · intro i σ τ h
    have h' : below (reverseSpin τ) (reverseSpin σ) := by
      intro j
      have u := h j
      cases a : σ j <;> cases b : τ j <;> simp_all [reverseSpin]
    have a := upwards hq ht (N i) h
    have b := upwards hq ht (N i) h'
    have x := positive hq (N i) σ
    have y := positive hq (N i) (reverseSpin σ)
    have u := positive hq (N i) τ
    have v := positive hq (N i) (reverseSpin τ)
    dsimp only [heat]
    rw [div_le_div_iff (add_pos x y) (add_pos u v)]
    nlinarith only [mul_le_mul a b v.le u.le]
  · intro i σ
    have x := positive hq (N i) σ
    have y := positive hq (N i) (reverseSpin σ)
    simp only [heat,revrev]
    rw [add_comm (w q _ (reverseSpin σ))]
    have hb := (add_pos x y).ne'
    field_simp

theorem regular_polynomial (hq : 0≤q) (ht : q≤1) (N : V → Finset V) :
    regular (fun i => Fast190.put q (N i) i) := by
  refine ⟨?_,fun i => Fast190.attractive hq ht (N i) i,?_⟩
  · intro i σ
    obtain ⟨h,g⟩ := Fast190.jump_bounds hq ht (N i) i σ
    have a := (Fast190.bounds hq ht (N i).card).1
    dsimp only [Fast190.put]
    split <;> constructor <;> linarith
  · intro i σ
    dsimp only [Fast190.put]
    rw [reverse_jump]
    cases h : σ i <;> simp [reverseSpin,h]

theorem tagged_heat (hq : 0<q) (ht : q≤1) (N : V → Finset V)
    (l : ℕ → List V) (A : Finset V) :
    Summable (fun m => ((terms (fun i => heat q (N i)) l A m).map abs).sum) :=
  (Atoms190.absolute l (regular_heat hq ht N) A).1

theorem tagged_poly (hq : 0≤q) (ht : q≤1) (N : V → Finset V)
    (l : ℕ → List V) (A : Finset V) :
    Summable (fun m => ((terms (fun i => Fast190.put q (N i) i) l A m).map abs).sum) :=
  (Atoms190.absolute l (regular_polynomial hq ht N) A).1

#print axioms upwards
#print axioms regular_heat
#print axioms regular_polynomial
#print axioms tagged_heat
#print axioms tagged_poly
end
end Heat190
