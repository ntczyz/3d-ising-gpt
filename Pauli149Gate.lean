import Pauli149Update
open scoped BigOperators Matrix
namespace Pauli149
open Finset Tile148 Diagonal148
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev Label (I : Type*) := Finset I × Config I
def colored (z : Config I) (x : Label I) := chi x.1 z • word x.1 x.2

def next (x : Label I) (G : Finset I) (A : Finset (I × I)) : Label I :=
    (fire x.1 A.toList, turn x.2 G)

theorem colored_step (t : ℝ) (ht : 0<t) (lt : t<1) (E : Finset (I × I))
    (z : Config I) (ok : ∀ e ∈ E, pair z e = -1) (x : Label I) :
    back t E * colored z x * forward t E =
      ∑ G ∈ x.1.powerset, ∑ A ∈ (cut (turn x.2 G) E).powerset,
        (verticalWeight t x.1 G * charge t (cut (turn x.2 G) E) A) • colored z (next x G A) := by
  unfold colored
  rw [Matrix.mul_smul, Matrix.smul_mul, step t ht lt, smul_sum]
  apply sum_congr rfl
  intro G _
  rw [smul_sum]
  apply sum_congr rfl
  intro A ha
  have h := positive_pair t (cut (turn x.2 G) E) A x.1 z
    (fun e he => ok e (mem_filter.mp (mem_powerset.mp ha he)).1)
  simp only [smul_smul,next]
  rw [mul_left_comm (chi x.1 z),h,mul_assoc]

def allowed (E : Finset (I × I)) (x y : Label I) : Prop :=
    ∃ G ∈ x.1.powerset, ∃ A ∈ (cut (turn x.2 G) E).powerset, next x G A=y

def coef (t : ℝ) (E : Finset (I × I)) (x y : Label I) :=
  ∑ G ∈ x.1.powerset, ∑ A ∈ (cut (turn x.2 G) E).powerset,
    if next x G A=y then verticalWeight t x.1 G * charge t (cut (turn x.2 G) E) A else 0

theorem coef_pos (t : ℝ) (ht : 0<t) (lt : t<1) (E : Finset (I × I)) (x y : Label I) :
    0 < coef t E x y ↔ allowed E x y := by
  constructor
  · intro h
    by_contra hn
    have zero : coef t E x y = 0 := by
      exact sum_eq_zero fun G hg => sum_eq_zero fun A ha =>
        if_neg (fun h => hn ⟨G,hg,A,ha,h⟩)
    exact h.ne' zero
  · rintro ⟨G,hg,A,ha,rfl⟩
    have wp (K : Finset I) (B : Finset (I × I)) :
        0 ≤ (if next x K B=next x G A then
          verticalWeight t x.1 K * charge t (cut (turn x.2 K) E) B else 0) := by
      split
      · exact (weight_pos _ ht lt _ _ _ _).le
      · exact le_rfl
    have h := single_le_sum (fun K (_ : K ∈ x.1.powerset) =>
      sum_nonneg (fun B (_ : B ∈ (cut (turn x.2 K) E).powerset) => wp K B)) hg
    apply lt_of_lt_of_le _ h
    apply lt_of_lt_of_le _ (single_le_sum (fun B _ => wp G B) ha)
    rw [if_pos rfl]
    exact weight_pos _ ht lt _ _ _ _

-- Global spin-flip parity and the quadratic character, both in ±1 form.
def qsign (z : Config I) (x : Label I) :=
    chi x.1 z * ∏ i ∈ univ \ x.1, spin (x.2 i)

def grade (z : Config I) (x : Label I) : ℝ × ℝ :=
    (chi x.1 (fun _ => true), qsign z x)

theorem qsign_aux (z : Config I) (S : Finset I) (F : Config I) :
    qsign z (S,F) = chi S z * chi S F * parity F := by
  have h : parity F = (∏ i ∈ univ \ S, spin (F i)) * chi S F :=
    (prod_sdiff (subset_univ S)).symm
  rw [h]
  unfold qsign
  simp only

  have hs := chi_sq S F
  linear_combination -(chi S z * ∏ i ∈ univ \ S, spin (F i))*hs

theorem grade_site (z : Config I) (x : Label I) (G : Finset I) (hg : G ⊆ x.1) :
    grade z (x.1,turn x.2 G) = grade z x := by
  simp only [grade,qsign,Prod.mk.injEq,true_and]
  congr 1
  exact prod_congr rfl (fun i hi => by
    have h : i ∉ G := fun h => (mem_sdiff.mp hi).2 (hg h)
    simp [turn,h])

theorem grade_edges (z : Config I) (x : Label I) (A : Finset (I × I))
    (hz : ∀ e ∈ A, pair z e = -1) (hf : ∀ e ∈ A, pair x.2 e = -1) :
    grade z (fire x.1 A.toList,x.2) = grade z x := by
  have one : ∀ e ∈ A, pair (fun _ => true) e = 1 := fun e _ => by norm_num [pair,spin]
  rcases x with ⟨S,F⟩
  unfold grade
  simp only [qsign_aux,chi_set]
  rw [prod_congr rfl one,prod_const_one,one_mul,prod_congr rfl hz,prod_congr rfl hf,
    prod_const]
  have h : ((-1:ℝ)^A.card)^2=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
  congr 1
  linear_combination (chi S z * chi S F * parity F)*h

theorem grade_fixed (E : Finset (I × I)) (z : Config I) (hz : ∀ e ∈ E, pair z e = -1)
    {x y : Label I} (h : allowed E x y) : grade z y = grade z x := by
  obtain ⟨G,hg,A,ha,rfl⟩ := h
  have hf (e : I × I) (he : e ∈ A) : pair (turn x.2 G) e = -1 := by
    have h := (mem_filter.mp (mem_powerset.mp ha he)).2
    unfold pair
    cases a : turn x.2 G e.1 <;> cases b : turn x.2 G e.2 <;> norm_num [spin,a,b] at h ⊢
  exact (grade_edges z (x.1,turn x.2 G) A
    (fun e he => hz e (mem_filter.mp (mem_powerset.mp ha he)).1) hf).trans
    (grade_site z x G (mem_powerset.mp hg))

#print axioms colored_step
#print axioms coef_pos
#print axioms grade_fixed
end
end Pauli149
