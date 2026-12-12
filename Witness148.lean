import Diagonal148
import ThermoTail148

namespace Witness148
open Finset Filter Diagonal148
open scoped BigOperators
noncomputable section

def stay (t : ℝ) := (1+t^2)/(2*t)
def flip (t : ℝ) := (1-t^2)/(2*t)
def unused (t : ℝ) := (1+t^2)/(1-t^2)
def edge (t : ℝ) := 2*t/(1-t^2)

theorem factors (t : ℝ) (ht : 0<t) (lt : t<1) :
    1 < stay t ∧ 0 < flip t ∧ 1 ≤ unused t ∧ 0 < edge t ∧ flip t * edge t=1 := by
  have d : 0 < 1-t^2 := by nlinarith
  refine ⟨persistent t ht lt, div_pos d (by positivity), ?_, div_pos (by positivity) d, ?_⟩
  · rw [unused,le_div_iff d]
    nlinarith
  · unfold flip edge
    rw [div_mul_div_comm, mul_comm (1-t^2), div_self (by positivity)]

-- At growth step r+1 the r old spine levels give 2+2r(r+1) sites
-- and 4r+2 flips, so 2r(r-1) sites contribute the factor stay.
def resting (m : ℕ) : ℕ := ∑ i ∈ range m, 2*i*(i-1)
theorem counts (m : ℕ) :
    (∑ i ∈ range m, (4*i+2))=2*m^2 ∧
    (∑ i ∈ range m, 4*(i+1))=2*m^2+2*m ∧
    3*(resting m:ℝ)=2*(m:ℝ)*(m-1)*(m-2) := by
  induction m with
  | zero => simp [resting]
  | succ m ih =>
    obtain ⟨a,b,c⟩ := ih
    unfold resting at c ⊢
    rw [sum_range_succ,sum_range_succ,sum_range_succ,a,b,Nat.cast_add,Nat.cast_succ]
    refine ⟨by ring, by ring, ?_⟩
    cases m with
    | zero => norm_num [sum_range_succ]
    | succ m =>
      rw [Nat.succ_sub_one]
      push_cast at *
      linear_combination c

theorem step_sites (i : ℕ) : 2*i*(i-1)+(4*i+2)=sites i := by
  cases i with
  | zero => rfl
  | succ i => rw [Nat.succ_sub_one]; unfold sites; ring

theorem resting_ge (m : ℕ) (hm : 3≤m) :
    ThermoTail148.inner (m-3) ≤ (resting m:ℝ) := by
  rw [ThermoTail148.inner_count,Nat.cast_sub hm]
  have h : (3:ℝ)≤m := by exact_mod_cast hm
  norm_num only [Nat.cast_ofNat]
  nlinarith only [(counts m).2.2, mul_nonneg (show (0:ℝ)≤m-2 by linarith)
      (show (0:ℝ)≤9*m-15 by linarith)]

-- Site and path indices may be assigned arbitrary distinct natural labels.
-- The path list records the actual horizontal edges in time order.
structure Path where
  pauses : ℕ
  flips : ℕ
  omitted : ℕ
  selected : List (ℕ × ℕ)
  eta : ℝ

def signed (t : ℝ) (z : ℕ → ℝ) (root : Finset ℕ) (w : Path) : ℝ :=
    stay t ^ w.pauses * flip t ^ w.flips * unused t ^ w.omitted *
      ((-edge t) ^ w.selected.length * color z (fire root w.selected)) * w.eta

def positive (t : ℝ) (w : Path) : ℝ :=
    stay t ^ w.pauses * flip t ^ w.flips * unused t ^ w.omitted *
      edge t ^ w.selected.length * w.eta

theorem signed_eq (t : ℝ) (z : ℕ → ℝ) (root : Finset ℕ) (w : Path)
    (hz : ∀ i, z i ^ 2 = 1) (hr : color z root = -1)
    (ha : ∀ e ∈ w.selected, z e.1 * z e.2 = -1) :
    signed t z root w = -positive t w := by
  unfold signed positive
  rw [checker_sign z hz root w.selected ha, hr, ←mul_assoc ((-edge t)^_),
    ←mul_pow, neg_mul_neg, mul_one]
  ring

def witness (t R : ℝ) (m : ℕ) := stay t ^ resting m * (edge t * R)^(2*m)

theorem one_path (t R : ℝ) (m : ℕ) (w : Path)
    (ht : 0<t) (lt : t<1) (hR : 0<R)
    (hp : w.pauses=resting m) (hg : w.flips=2*m^2)
    (he : w.selected.length=2*m^2+2*m) (hη : R^(2*m)≤w.eta) :
    witness t R m ≤ positive t w := by
  obtain ⟨hs,hb,hc,hd,heq⟩ := factors t ht lt
  unfold positive
  rw [hp,hg,he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hη (by have := zero_lt_one.trans_le hc; positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
      (show 0 ≤ stay t ^ resting m * flip t ^ (2*m^2) by positivity)
      (one_le_pow_of_one_le hc w.omitted)) (pow_nonneg hd.le _)) (pow_nonneg hR.le _))
  rw [pow_add, ←mul_assoc, mul_assoc (stay t ^ _), ← mul_pow, heq, one_pow, mul_one]
  unfold witness
  rw [mul_pow, mul_assoc]

-- Choose a checkerboard configuration minimizing the squared centered value.
-- A lower bound for the probability of the whole event suffices, even though
-- the individual eta ratios depend on the exterior configuration.
theorem event_choice {ι : Type*} (all check : Finset ι)
    (subset : check ⊆ all) (mass value : ι → ℝ) (q : ℝ)
    (hpos : 0 < q) (hn : ∀ i ∈ all, 0 ≤ mass i)
    (hcheck : q ≤ ∑ i ∈ check, mass i) :
    ∃ k ∈ check, q * (value k)^2 ≤ ∑ i ∈ all, mass i * (value i)^2 := by
  have hne : check.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at hcheck
    exact hpos.not_le hcheck
  obtain ⟨k, hk, least⟩ := exists_min_image check (fun i => (value i)^2) hne
  refine ⟨k,hk,?_⟩
  calc
    _ ≤ (∑ i ∈ check, mass i) * (value k)^2 :=
      mul_le_mul_of_nonneg_right hcheck (sq_nonneg _)
    _ ≤ ∑ i ∈ check, mass i * (value i)^2 := by
      rw [sum_mul]
      exact sum_le_sum (fun i hi =>
        mul_le_mul_of_nonneg_left (least i hi) (hn i (subset hi)))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg subset
      (fun i hi _ => mul_nonneg (hn i hi) (sq_nonneg _))

-- A finite checkerboard event with a specified double-spine witness.
-- No lower bound for its total signed sum is assumed.
structure Board (t P R M : ℝ) (m : ℕ) where
  z : ℕ → ℝ
  root : Finset ℕ
  hz : ∀ i, z i ^ 2 = 1
  hr : color z root = -1
  ids : Finset ℕ
  path : ℕ → Path
  adj : ∀ i ∈ ids, ∀ e ∈ (path i).selected, z e.1 * z e.2 = -1
  pos : ∀ i ∈ ids, 0 ≤ (path i).eta
  tip : ℕ
  mem : tip ∈ ids
  hp : (path tip).pauses=resting m
  hg : (path tip).flips=2*m^2
  he : (path tip).selected.length=2*m^2+2*m
  ratio : R^(2*m) ≤ (path tip).eta
  mean : ℝ
  mean_pos : 0 ≤ mean
  event : P^(2*(m+1)^2)*((∑ i ∈ ids, signed t z root (path i))-mean)^2 ≤ M

theorem sum_lower (t P R M : ℝ) (m : ℕ) (B : Board t P R M m)
    (ht : 0<t) (lt : t<1) (hP : 0<P) (hR : 0<R) :
    P^(2*(m+1)^2)*witness t R m ^ 2 ≤ M := by
  obtain ⟨hs,hb,hc,hd,_⟩ := factors t ht lt
  have sign : (∑ i ∈ B.ids, signed t B.z B.root (B.path i)) =
      -(∑ i ∈ B.ids, positive t (B.path i)) := by
    rw [←sum_neg_distrib]
    exact sum_congr rfl (fun i hi => signed_eq _ _ _ _ B.hz B.hr (B.adj i hi))
  have h := one_path t R m (B.path B.tip) ht lt hR B.hp B.hg B.he B.ratio
  have lower : witness t R m ≤ ∑ i ∈ B.ids, positive t (B.path i) := by
    refine h.trans (single_le_sum (f:=fun i => positive t (B.path i)) ?_ B.mem)
    intro i hi
    have hx := B.pos i hi
    unfold positive
    positivity
  refine le_trans ?_ B.event
  rw [sign, ←neg_add', neg_sq]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left (by unfold witness; positivity) (lower.trans (le_add_of_nonneg_right B.mean_pos)) 2)
    (by positivity)


def cost (t P R : ℝ) := 8*|Real.log P| + 4*|Real.log (edge t * R)|

theorem cubic (t P R M : ℝ) (m : ℕ) (hm : 3≤m)
    (ht : 0<t) (lt : t<1) (hP : 0<P) (hR : 0<R)
    (low : P^(2*(m+1)^2)*witness t R m ^ 2 ≤ M) :
    2*Real.log (stay t)*ThermoTail148.inner (m-3) - cost t P R * (m:ℝ)^2 ≤ Real.log M := by
  obtain ⟨hs,_,_,hd,_⟩ := factors t ht lt
  unfold witness at low
  have hh := Real.log_le_log (by positivity) low
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hh
  push_cast at hh
  have loga := Real.log_pos hs
  have near := mul_le_mul_of_nonneg_left (resting_ge m hm) loga.le
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  have lh : 2*((m:ℝ)+1)^2 ≤ 8*(m:ℝ)^2 := by linarith only [hm',sq_nonneg ((m:ℝ)-1)]
  have rh : (m:ℝ) ≤ (m:ℝ)^2 := by linarith only [hm',sq_nonneg ((m:ℝ)-1)]
  have h₁ := mul_le_mul_of_nonneg_left (neg_le_abs (Real.log P))
    (show 0≤2*((m:ℝ)+1)^2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (neg_le_abs (Real.log (edge t * R)))
    (show 0≤(m:ℝ) by positivity)
  unfold cost
  linarith only [hh,near,h₁,h₂,mul_le_mul_of_nonneg_right lh (abs_nonneg (Real.log P)),
    mul_le_mul_of_nonneg_right rh (abs_nonneg (Real.log (edge t * R)))]

-- Finite paths need only be available eventually along the volume exhaustion,
-- for each fixed m. The estimates before this limit do not involve pressure.
def Exhaustion (t P R : ℝ) (b : ℕ → ℝ) : Prop :=
  ∀ m ≥ 3, ∃ M : ℕ → ℝ, Tendsto M atTop (nhds (b (2*m))) ∧
    (∀ᶠ n in atTop, Nonempty (Board t P R (M n) m))

theorem lower_limit (t P R : ℝ) (b : ℕ → ℝ)
    (ht : 0<t) (lt : t<1) (hP : 0<P) (hR : 0<R) (ex : Exhaustion t P R b) :
    ∀ m ≥ 3, 2*Real.log (stay t)*ThermoTail148.inner (m-3) -
         cost t P R * (m:ℝ)^2 ≤ Real.log (b (2*m)) := by
  intro m hm
  obtain ⟨M,hM,hB⟩ := ex m hm
  apply cubic _ _ _ _ _ hm ht lt hP hR
  apply ge_of_tendsto hM
  filter_upwards [hB] with n hn
  exact hn.elim (fun B => sum_lower _ _ _ _ _ B ht lt hP hR)

theorem excludes {I : Type*} [Fintype I] [DecidableEq I]
    (t P R : ℝ) (ht : 0<t) (lt : t<1) (hP : 0<P) (hR : 0<R)
    (b : ℕ → ℝ) (ex : Exhaustion t P R b) (hp : ∀ n, 0 < b n) (hm : Monotone b)
    (hc : ∀ n, b (n+1)^2 ≤ b n * b (n+2))
    (r : I → ℕ) (distinct : Function.Injective r) (p : Growth148.Relation I)
    (hb : Growth148.bounded p)
    (nz : ∃ i, MovingPole148.grad (Growth148.jets (ThermoTail148.normalized b) r) p i ≠ 0) :
    MovingPole148.ev (Growth148.jets (ThermoTail148.normalized b) r) p ≠ 0 := by
  exact ThermoTail148.excludes b hp hm hc (Real.log (stay t)) (cost t P R)
    (Real.log_pos (persistent t ht lt)) (lower_limit t P R b ht lt hP hR ex) r distinct p hb nz

#print axioms event_choice
#print axioms factors
#print axioms counts
#print axioms step_sites
#print axioms resting_ge
#print axioms signed_eq
#print axioms one_path
#print axioms sum_lower
#print axioms cubic
#print axioms lower_limit
#print axioms excludes
end
end Witness148

