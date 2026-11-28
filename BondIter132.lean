import FiniteLocal132
namespace BondIter132
open Thinning132 CoverDuality132 CoveredSources132 CoverChain132 CoverMask132 CoverRecurrence132 FiniteLocal132
open scoped BigOperators
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]

def coeff (a b : I → V) (E : Finset I) (w : ℝ) (B : Finset I) :=
  (1-w^2)^B.card/scale a b (Thinning132.footprint a b B) E w
def nextRegion (a b : I → V) (E B : Finset I) := incident a b E (Thinning132.footprint a b B)
def value (a b : I → V) (E : Finset I) (w : ℝ) : ℕ → Finset I → ℝ
  | 0,B => if B=∅ then 1 else 0
  | n+1,B => coeff a b E w B*∑ C∈(nextRegion a b E B).powerset,(-1:ℝ)^C.card*value a b E w n C

def event {E : Finset I} (B : Finset I) (A : State E) : ℝ := if B⊆A.val then 1 else 0

theorem next (a b : I → V) (w : ℝ) (hw : 0<w) (lt : w<1) {E B : Finset I} (hB : B⊆E) (A : State E) :
    expected a b w (event B) A=coeff a b E w B*∑ C∈(nextRegion a b E B).powerset,(-1:ℝ)^C.card*event C A := by
  have push:=CoverUpdate132.inclusion a b w hw lt hB A
  rw [sample a b w hw lt]
  simp only [event,mul_ite,mul_one,mul_zero,push]
  simp only [avoid a b E A.val (Finset.mem_powerset.mp A.property)]
  change (if Disjoint A.val (nextRegion a b E B) then coeff a b E w B else 0)=_
  rw [←sieve]
  split_ifs <;> simp

theorem map_sum {J : Type*} (a b : I → V) (w : ℝ) {E : Finset I} (n : ℕ) (c : ℝ) (S : Finset J)
    (k : J → ℝ) (f : J → State E → ℝ) (A : State E) :
    observable a b w n (fun D => c*∑ j∈S,k j*f j D) A=c*∑ j∈S,k j*observable a b w n (f j) A := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    simp only [observable,Function.iterate_succ_apply'] at *
    conv_lhs => rw [expected]
    conv_rhs => arg 2; arg 2; ext j; arg 2; rw [expected]
    simp_rw [ih,mul_left_comm (mask _ _ _ _ _) c,←Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro M _
    ring

theorem exact (a b : I → V) (w : ℝ) (hw : 0<w) (lt : w<1) {E : Finset I} (n : ℕ) {B : Finset I} (hB : B⊆E) :
    value a b E w n B=observable a b w n (event B) (empty E) := by
  induction n generalizing B with
  | zero =>
    have h : B⊆∅ ↔ B=∅ := ⟨fun s => Finset.Subset.antisymm s (Finset.empty_subset _),by rintro rfl; rfl⟩
    simp [value,observable,event,empty,h]
  | succ n ih =>
    rw [value]
    change _=observable a b w n (expected a b w (event B)) (empty E)
    rw [show expected a b w (event (E:=E) B)=(fun A => coeff a b E w B*
      ∑ C∈(nextRegion a b E B).powerset,(-1:ℝ)^C.card*event C A) from funext (next a b w hw lt hB),
      map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro C hC
    rw [ih ((Finset.mem_powerset.mp hC).trans (Finset.filter_subset _ _))]

theorem finite_error (a b : I → V) (E : Finset I) (K : ℝ) (hk : 0<K) (α : ℝ) (ha : 0≤α)
    (cap : ∀ e∈E,chance a b (Real.exp (-2*K)) E e*(LocalMask132.near a b E e).card≤α)
    (n : ℕ) {e : I} (he : e∈E) (distinct : a e≠b e) :
    let w:=Real.exp (-2*K)
    |(4/(1-w^2)*value a b E w n {e}-1)-GibbsMono105.corr E a b K (GraphSources105.ends (a e) (b e))|
      ≤4/(1-w^2)*α^n := by
  let w:=Real.exp (-2*K)
  have hw : 0<w:=Real.exp_pos _
  have lt : w<1 := Real.exp_lt_one_iff.mpr (by linarith)
  have single : event (E:=E) {e}=LocalMask132.occupied e := by funext A; simp [event,LocalMask132.occupied]
  dsimp only
  rw [exact a b w hw lt n (Finset.singleton_subset_iff.mpr he),single]
  exact ising_error a b E K hk α ha cap n he distinct (empty E)

#print axioms exact
#print axioms finite_error
end
end BondIter132
