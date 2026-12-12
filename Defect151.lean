import Budget151

/-! Convert the exponential test into a bound on the mean single-site
    conditional residual, grouped by finitely many separated color classes. -/
open Finset Mirror150 Return150 Tile148 Pauli149 Words151 Real IsingPair150
open scoped BigOperators Matrix
noncomputable section
namespace Budget151
variable {I J C : Type*} [Fintype I] [DecidableEq I] [Fintype C]
variable {t q α z L : ℝ} {E : Finset (I × I)} {v : Config I → ℝ}

def avg (S : Finset J) (p : J → ℝ) (g : J → ℝ) := ∑ w ∈ S, p w * g w
def duration (w : Track I) : ℝ := w.length

theorem tangent {S : Finset J} {p Y m : J → ℝ} {a : ℝ}
    (pn : ∀ w, 0≤p w) (mass : ∑ w ∈ S, p w = 1)
    (h : ∑ w ∈ S, p w * exp (Y w - m w * a) ≤ 1) :
    avg S p Y ≤ avg S p m * a := by
  have f : ∑ w ∈ S, p w * (Y w - m w * a + 1) ≤ 1 :=
    (sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left (add_one_le_exp _) (pn w))).trans h
  simp only [mul_add,mul_one,mul_sub,sum_add_distrib,sum_sub_distrib,mass,←mul_assoc,
    ←sum_mul] at f
  unfold avg
  linarith

theorem one_class {A : Mat I} (pos : Positive A) (pv : ∀ i, 0<v i) (eig : A *ᵥ v=α • v)
    (hl : 0<L) (scale : α*z≤L)
    {R : ℕ} {l : List I} (root : IsRoot A l R z) (k : ℕ)
    (F N : Track I → ℝ) (u : ℝ)
    (tilt : BridgeBound A (fun w => u*F w-u^2*N w)) :
    let S := pack plus (words R l) (k+1)
    let p := wt A z
    u*avg S p F ≤ avg S p duration*log (2*L) + u^2*avg S p N := by
  have sum := tilt_sum pos pv eig root.1 hl scale tilt R l k
  have g := tangent (m:=duration) (a:=log (2*L)) (Y:=fun w => u*F w-u^2*N w)
    (fun w => show 0 ≤ wt A z w from mul_nonneg (pow_nonneg root.1.le _) (path_nn pos _ w))
    (exact_mass A R l root (k+1)) sum
  dsimp only
  unfold avg at *
  simp only [mul_sub,sum_sub_distrib,mul_left_comm (wt A z _),←mul_sum] at g
  linarith

theorem combine {S : Finset J} {p m : J → ℝ} (pos : ∀ j, 0≤p j)
    (F N : C → J → ℝ) (u B W : ℝ)
    (budget : ∀ c, u*avg S p (F c) ≤ avg S p m * B + u^2 * avg S p (N c))
    (size : ∀ j ∈ S, ∑ c, N c j ≤ W^2 * m j) :
    u*avg S p (fun j => ∑ c, F c j) ≤
      Fintype.card C * (avg S p m * B) + u^2 * (W^2 * avg S p m) := by
  have split (G : C → J → ℝ) : avg S p (fun j => ∑ c, G c j) = ∑ c, avg S p (G c) := by
    simp only [avg,mul_sum]
    rw [sum_comm]
  have b := sum_le_sum (s:=univ) (fun c _ => budget c)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,←mul_sum,←mul_sum] at b
  have s : ∑ c, avg S p (N c) ≤ W^2*avg S p m := by
    rw [←split,avg,avg,mul_sum]
    apply sum_le_sum
    intro w hw
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (size w hw) (pos w)
  rw [split F]
  exact b.trans (add_le_add_left (mul_le_mul_of_nonneg_left s (sq_nonneg _)) _)

theorem elapsed {S : Finset (Track I)} {p : Track I → ℝ}
    (pos : ∀ w, 0≤p w) (mass : ∑ w ∈ S, p w = 1) (len : ∀ w ∈ S, 1 ≤ w.length) :
    0 < avg S p duration := by
  apply lt_of_lt_of_le one_pos
  rw [←mass]
  exact sum_le_sum (fun w h => le_mul_of_one_le_right (pos w) (by
    have e := len w h
    unfold duration
    exact_mod_cast e))

theorem normalize {F T W B count : ℝ} (ht : 0<T) (hw : 0<W)
    (upper : (1/W)*F ≤ count*(T*B)+(1/W)^2*(W^2*T))
    (lower : (-(1/W))*F ≤ count*(T*B)+(-(1/W))^2*(W^2*T)) :
    |F/(W^2*T)| ≤ (1+count*B)/W := by
  have g : (1/W)^2*(W^2*T)=T := by field_simp
  rw [g] at upper
  rw [neg_sq,g] at lower
  rw [abs_div,abs_of_pos (show 0<W^2*T by positivity),div_le_div_iff (by positivity) hw]
  rw [one_div,inv_mul_eq_div,div_le_iff hw] at upper
  rw [neg_mul,one_div,inv_mul_eq_div,←neg_div,div_le_iff hw] at lower
  have h : |F| ≤ (count*(T*B)+T)*W := abs_le.mpr ⟨by linarith,upper⟩
  exact (mul_le_mul_of_nonneg_right h hw.le).trans (by apply le_of_eq; ring)

#print axioms tangent
#print axioms one_class
#print axioms combine
#print axioms normalize
end Budget151

