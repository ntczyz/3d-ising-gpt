import Single154Pulse
open Tile148 Pauli149 Mirror150 Channel154 IsingPair150 Finset
open scoped Matrix BigOperators
noncomputable section
namespace Single154

def test {J : Type*} [Fintype J] [DecidableEq J] (L : Sq J) (z : ℝ) :=
  gap L z (solve L z (fun _ => 1))=(fun _ => 1) ∧ ∀ i,0<solve L z (fun _ => 1) i

theorem test_safe {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {L : Sq I} {z : ℝ} (h : ∀ i j,0<L i j) (hz : 0<z) : Safe L z ↔ test L z := by
  constructor
  · intro s
    exact ⟨s.right h _,s.positive h hz (fun _ => one_pos)⟩
  rintro ⟨q,p⟩
  refine ⟨_,p,fun i => sub_pos.mp ?_⟩
  exact lt_of_lt_of_eq one_pos (congrFun q i).symm

variable {J : Type*} [Fintype J] [DecidableEq J]
local notation "EJ" => Finset ((Unit⊕Unit⊕Unit⊕J)×(Unit⊕Unit⊕Unit⊕J))

def lift (v : Config J → ℝ) (x : Config (Unit⊕J)) :=
  if x (Sum.inl ()) then v (invert (x ∘ Sum.inr)) else v (x ∘ Sum.inr)
def trace (v : Config (Unit⊕J) → ℝ) (x : Config J) :=
  v (Sum.elim plus x)

theorem trace_lift (v : Config J → ℝ) : trace (lift v)=v := rfl

theorem lift_trace (w : Config (Unit⊕J) → ℝ) (e : w ∘ invert=w) :
    lift (trace w)=w := by
  funext x
  have p : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr)=x := split.left_inv x
  rw [←p]
  rcases casesBit (x ∘ Sum.inl) with a|a
  · rw [a];rfl
  rw [a]
  have u := congrFun e (Sum.elim minus (x ∘ Sum.inr))
  rw [Function.comp_apply,inv_elim] at u
  exact u

def eighth (t : ℝ) (E : EJ) (z : ℝ) (v : Config J → ℝ) :=
  trace (cycle t E z (lift v))

def admissible (t : ℝ) (E : EJ) (z : ℝ) :=
  test (keep t E plus) z ∧ test (keep t E minus) z

theorem eighth_root {t : ℝ} (ht : 0<t) (lt : t<1) (E : EJ) (z : ℝ) :
    Root (forward t E) z ↔ 0<z ∧ admissible t E z ∧
      ∃ v : Config J → ℝ,(∀ i,0<v i) ∧ eighth t E z v=v := by
  rw [cycle_root ht lt]
  constructor
  · rintro ⟨hz,⟨sa,sb⟩,x,hx,he,h⟩
    refine ⟨hz,⟨(test_safe (keep_pos ht lt E _) hz).mp sa,(test_safe (keep_pos ht lt E _) hz).mp sb⟩,
      trace x,fun _ => hx _,?_⟩
    unfold eighth
    rw [lift_trace x he,h]
  rintro ⟨hz,⟨sa,sb⟩,v,hv,q⟩
  have eq := congrArg lift q
  unfold eighth at eq
  rw [lift_trace _ (cycle_even _ _ _ _)] at eq
  refine ⟨hz,⟨(test_safe (keep_pos ht lt E _) hz).mpr sa,(test_safe (keep_pos ht lt E _) hz).mpr sb⟩,
    lift v,?_,?_,eq⟩
  · intro x
    unfold lift
    split <;> apply hv
  have m := cycle_even t E z (lift v)
  rw [eq] at m
  exact m

theorem eighth_perron {t q : ℝ} (ht : 0<t) (lt : t<1) (hq : 0<q) (hc : compatible q t)
    (E : EJ) :
    ∃ α v,PositivePair t q E α v ∧ ∀ z : ℝ,
      (0<z ∧ admissible t E z ∧ ∃ x : Config J → ℝ,(∀ i,0<x i) ∧ eighth t E z x=x)
        ↔ scale q E*z=α := by
  obtain ⟨α,v,h⟩ := exists_pair t q ht lt hq E
  exact ⟨α,v,h,fun z => (eighth_root ht lt E z).symm.trans (value hq hc _ z α v h)⟩

#print axioms test_safe
#print axioms lift_trace
#print axioms eighth_root
#print axioms eighth_perron
end Single154
