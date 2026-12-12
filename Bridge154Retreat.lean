import Bridge154Seam
import Solution153
open scoped Matrix BigOperators
open Finset Tile148 Mirror150 Return150 Words151 Fold151Rank Disjoint153 IsingPair150
open Pauli149 (Mat plus T compatible)
open Bridge153 (order)
noncomputable section
namespace Bridge154
variable {I J α : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
local notation "W" => Config J
local notation "S" => Config (I ⊕ J)

def retreat [Fintype α] (P : α → α → ℝ) (F : List α → ℝ) : List α → ℝ
  | [] => 0
  | x::p => ∑ y, P x y * F (y::x::p)

theorem retreat_pref [Fintype α] (P : α → α → ℝ) {F : List α → ℝ} {d : ℕ}
    (pre : Pref (d+2) F) : Pref (d+1) (retreat P F) := by
  intro p q h
  cases p with
  | nil => simp at h
  | cons x p =>
    rw [List.cons_append,retreat,retreat]
    apply sum_congr rfl
    intro i _
    rw [←List.cons_append,←List.cons_append,pre]
    simp only [List.length_cons] at h ⊢
    omega

theorem retreat_bound [Fintype α] {P : α → α → ℝ} {π : α → ℝ} {r : ℝ}
    (k : Mixing P π r) {F : List α → ℝ} (hf : ∀ v, |F v|≤1) (u : List α) :
    |retreat P F u| ≤ 1 := by
  cases u with
  | nil => simp [retreat]
  | cons x u => exact k.row_bound (f:=fun i j => F (j::i::u)) (fun _ _ => hf _) x

def rightPath (I : Type*) (F : List W → ℝ) (v : List (Config (I⊕J))) :=
  F (v.map (fun x => x ∘ Sum.inr))

theorem right_pref (I : Type*) {F : List W → ℝ} {d : ℕ} (pre : Pref d F) :
    Pref d (rightPath I F) := by
  intro p q h
  rw [rightPath,List.map_append,pre]
  · rfl
  simpa using h

variable {t q x y a : ℝ} {G : Finset (J × J)} {h : Config J → ℝ}

theorem residual_center (I : Type*) (eig : PositivePair t q G a h) (F : List W → ℝ) :
    Centered t q G h (residual (rightPath I F)
      (rightPath I (retreat (transition (T t q G) a h) F))) := by
  intro j v b
  let X := fun i k : W => F (k::i::(v.map (fun x => x ∘ Sum.inr)))
  have e (k : W) :
      residual (rightPath I F) (rightPath I (retreat (transition (T t q G) a h) F))
        (Sum.elim b k) j v =
      center (transition (T t q G) a h) X (j ∘ Sum.inr) k := by
    simp only [center,row,X,residual,rightPath,List.map_cons,retreat,
      show Sum.elim b k ∘ Sum.inr=k from rfl]
    ring
  simp only [e]
  exact centered eig X _

theorem residual_bound (I : Type*) {P : W → W → ℝ} {π : W → ℝ} {r : ℝ}
    (k : Mixing P π r) {F : List W → ℝ} (hf : ∀ v, |F v|≤1) (i j : Config (I⊕J)) (v) :
    |residual (rightPath I F) (rightPath I (retreat P F)) i j v| ≤ 1 := by
  have e : |rightPath I F (i::j::v)|≤1 := hf _
  have g : |rightPath I (retreat P F) (j::v)|≤1 := retreat_bound k hf _
  rw [residual]
  exact abs_le.mpr ⟨by linarith [abs_le.mp e,abs_le.mp g],by linarith [abs_le.mp e,abs_le.mp g]⟩

theorem ahead_linear [Fintype α] (P : α → α → ℝ) (v : α → ℝ)
    (n : ℕ) (F : α → List α → ℝ) (i : α) :
    ahead P n (fun l => ∑ j,v j*F j l) i = ∑ j,v j*ahead P n (F j) i := by
  induction n generalizing i F with
  | zero => rfl
  | succ n ih =>
    simp only [ahead,ih (fun j l => F j (i::l)),mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    ring

theorem ahead_retreat [Fintype α] (P : α → α → ℝ) (n : ℕ) (F : List α → ℝ) (j : α) :
    ahead P n (retreat P F) j =
      ∑ i,P j i * ahead P n (fun l => F (i::l)) j := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [ahead,retreat,ahead_linear P (P j) n (fun i l => F (i::j::l)),mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro k _
    ring

theorem true_retreat (eig : PositivePair t q G a h) (d : ℕ) (F : List W → ℝ) :
    let P := transition (T t q G) a h
    avg (square h) (ahead P (d+1) F) = avg (square h) (ahead P d (retreat P F)) := by
  let P := transition (T t q G) a h
  have e (i j : W) : square h i * P i j = square h j * P j i := by
    have ai := eig.positive i
    have aj := eig.positive j
    have a0 := eig.root
    have eq : T t q G i j = T t q G j i :=
      congrArg (fun X : Mat J => X j i) (OrbitInsert149.T_symmetric t q G)
    dsimp [square,P,transition]
    rw [eq]
    field_simp
    ring
  change avg (square h) (ahead P (d+1) F) = _
  simp only [avg,ahead_retreat,ahead,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  exact (mul_assoc _ _ _).symm.trans ((congrArg (fun z => z * _) (e i j)).trans
    (mul_assoc _ _ _))

#print axioms retreat_pref
#print axioms residual_center
#print axioms true_retreat
end Bridge154
