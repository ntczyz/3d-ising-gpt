import Single154Cut
open Tile148 Pauli149 Mirror150 Channel154 IsingPair150 Finset
open scoped Matrix BigOperators
noncomputable section
namespace Single154
variable {J : Type*} [Fintype J] [DecidableEq J]
local notation "EJ" => Finset ((Unit⊕Unit⊕Unit⊕J)×(Unit⊕Unit⊕Unit⊕J))

def testCut (L : Mat (Unit⊕J)) (z : ℝ) :=
  test (row L plus plus) z ∧ test (small L z) z

theorem test_cut {L : Mat (Unit⊕J)} {z : ℝ} (h : ∀ i j,0<L i j) (hz : 0<z) :
    test L z ↔ testCut L z := by
  have p (a b : Bit) (i j) : 0<row L a b i j := h _ _
  rw [←test_safe h hz,cut_safe h hz,testCut,←test_safe (p _ _) hz]
  apply and_congr_right
  intro s
  exact test_safe (schur_positive hz s (p _ _) (p _ _) (p _ _) (p _ _)) hz

def reducedSolve (L : Mat (Unit⊕J)) (z : ℝ) (x : Config (Unit⊕J) → ℝ) :=
  let a := solve (row L plus plus) z (take x plus)
  let v := solve (small L z) z (take x minus+row L minus plus *ᵥ a)
  merge (a+response z (row L plus plus) (row L plus minus) *ᵥ v) v

def reducedPulse (t : ℝ) (E : EJ) (z : ℝ) (b : Bit) (v : Config J → ℝ) :=
  trace (jump t E b *ᵥ reducedSolve (keep t E b) z (lift v))

theorem pulse_cut {t z : ℝ} (ht : 0<t) (lt : t<1) (hz : 0<z) (E : EJ) (b : Bit)
    (p : testCut (keep t E b) z) (v : Config J → ℝ) :
    reducedPulse t E z b v=trace (pulse t E z b (lift v)) := by
  have h := keep_pos ht lt E b
  have s := (test_safe h hz).mpr ((test_cut h hz).mpr p)
  unfold reducedPulse pulse
  rw [cut_solve h hz s]
  rfl

def feedback (t : ℝ) (E : EJ) (z : ℝ) :=
  0<z ∧ testCut (keep t E plus) z ∧ testCut (keep t E minus) z ∧
    ∃ v : Config J → ℝ,(∀ i,0<v i) ∧ reducedPulse t E z minus (reducedPulse t E z plus v)=v

theorem positive_feedback {t : ℝ} (ht : 0<t) (lt : t<1) (E : EJ) (z : ℝ) :
    Root (forward t E) z ↔ feedback t E z := by
  rw [eighth_root ht lt]
  unfold feedback admissible
  apply and_congr_right
  intro hz
  rw [test_cut (keep_pos ht lt E plus) hz,test_cut (keep_pos ht lt E minus) hz,and_assoc]
  apply and_congr_right
  intro pa
  apply and_congr_right
  intro pb
  apply exists_congr
  intro v
  have e : pulse t E z plus (lift v) ∘ invert=pulse t E z plus (lift v) := jump_even _ _ _ _
  rw [pulse_cut ht lt hz _ _ pb,pulse_cut ht lt hz _ _ pa,lift_trace _ e]
  rfl

theorem feedback_value {t q : ℝ} (ht : 0<t) (lt : t<1) (hq : 0<q) (hc : compatible q t)
    (E : EJ) :
    ∃ α v,PositivePair t q E α v ∧ ∀ z : ℝ, feedback t E z ↔ scale q E*z=α := by
  obtain ⟨α,v,h⟩ := exists_pair t q ht lt hq E
  exact ⟨α,v,h,fun z => (positive_feedback ht lt E z).symm.trans (value hq hc _ z α v h)⟩

#print axioms test_cut
#print axioms pulse_cut
#print axioms positive_feedback
#print axioms feedback_value
end Single154
