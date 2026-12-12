import Mirror149Symm
open scoped BigOperators Matrix
namespace Mirror149
open Finset Tile148 Diagonal148 Pauli149
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem found {J : Type*} (s : Finset J) (f : J → ℝ)
    (hn : ∀ j ∈ s, 0≤f j) :
    (0 < ∑ j ∈ s, f j) ↔ ∃ j ∈ s, 0<f j := by
  constructor
  · intro h
    by_contra neg
    push_neg at neg
    exact h.not_le (sum_nonpos neg)
  · exact sum_pos' hn

def hLink (E : Finset (I × I)) (x y : Label I) :=
    ∃ A ∈ (equalEdges E x.2).powerset, hNext x A = y
def vLink (x y : Label I) :=
    ∃ B ∈ (free x.1).powerset, vNext x B = y

theorem h_positive (q : ℝ) (hq : 1<q) (E : Finset (I × I)) (x y : Label I) :
    0 < killH q E x y ↔ hLink E x y := by
  have hp := zero_lt_one.trans hq
  have qi : q⁻¹ < 1 := by rw [←one_div,div_lt_iff hp,one_mul]; exact hq
  have a : 0<hflip q := div_pos (sub_pos.mpr (qi.trans hq)) (by norm_num)
  have b : 0<hstay q := by unfold hstay; positivity
  have h (A : Finset (I × I)) : 0 < hwt q (equalEdges E x.2) A := by
    unfold hwt; positivity
  rw [killH,Matrix.smul_apply,smul_eq_mul,mul_pos_iff_of_pos_left (by positivity),
    hKernel,Matrix.of_apply,found]
  · unfold hLink
    apply exists_congr
    intro A
    by_cases k : hNext x A=y <;> simp [k,h]
  · intro A _
    split
    · exact (h A).le
    · exact le_rfl

theorem v_positive (t : ℝ) (ht : 0<t) (lt : t<1) (x y : Label I) :
    0 < vKernel t x y ↔ vLink x y := by
  have a : 0<vflip t := by unfold vflip; nlinarith
  have b : 0<vstay t := by unfold vstay; positivity
  have h (B : Finset I) : 0 < vwt t x.1 B := by unfold vwt; positivity
  rw [vKernel,Matrix.of_apply,found]
  · unfold vLink
    apply exists_congr
    intro A
    by_cases k : vNext x A=y <;> simp [k,h]
  · intro B _
    split
    · exact (h B).le
    · exact le_rfl

theorem pair_positive {K L : Kernel I} (hk : SubMarkov K) (hl : SubMarkov L)
    (x y : Label I) : 0 < (K*L) x y ↔ ∃ z, 0<K x z ∧ 0<L z y := by
  rw [Matrix.mul_apply, found _ _ (fun j _ => mul_nonneg (hk.1 x j) (hl.1 j y))]
  simp only [mem_univ,true_and]
  apply exists_congr
  intro j
  rw [mul_pos_iff]
  exact or_iff_left (fun h => (hk.1 x j).not_lt h.1)

def step (E : Finset (I × I)) (x y : Label I) :=
    ∃ z, (∃ u, hLink E x u ∧ vLink u z) ∧ hLink E z y

theorem step_positive (t q : ℝ) (ht : 0<t) (lt : t<1) (hq : 1<q)
    (E : Finset (I × I)) (x y : Label I) :
    0 < P t q E x y ↔ step E x y := by
  have h := h_sub q hq.le E
  have v := v_sub (I:=I) t ht.le lt.le
  rw [P,pair_positive (sub_mul h v) h]
  simp only [pair_positive h v, h_positive _ hq, v_positive _ ht lt,step]

def path (E : Finset (I × I)) : ℕ → Label I → Label I → Prop
  | 0, x,y => x=y
  | n+1,x,y => ∃ z, step E x z ∧ path E n z y

theorem path_positive (t q : ℝ) (ht : 0<t) (lt : t<1) (hq : 1<q)
    (E : Finset (I × I)) (n : ℕ) (x y : Label I) :
    0 < (P t q E ^ n) x y ↔ path E n x y := by
  have p := process t q ht.le lt.le hq.le E
  induction n generalizing x with
  | zero =>
    rw [path,pow_zero,Matrix.one_apply]
    split <;> simp_all
  | succ n ih =>
    rw [path,pow_succ',pair_positive p (all_steps p n)]
    simp only [step_positive _ _ ht lt hq,ih]

#print axioms h_positive
#print axioms v_positive
#print axioms step_positive
#print axioms path_positive
end
end Mirror149

