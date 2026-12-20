import PrefixRev229Ghost
import PrefixRev229Axes

open Cubic Finset
noncomputable section
namespace Rev229

abbrev Cluster (R : ℕ) := Fin 3 → Fin R

def loc {R : ℕ} (x : Cluster R) : Plus.Site := offset (fun i => (x i).val)

theorem locUnique (R : ℕ) : Function.Injective (loc (R:=R)) := by
  intro x y h
  have a := offsetInj h
  exact funext fun i => Fin.ext (congrFun a i)

theorem locInside {R r : ℕ} (hr : R ≤ r) (x : Cluster R) : loc x ∈ Plus.box r := by
  rw [Plus.mem_box]
  intro i
  change -(r:ℤ) ≤ ((x i).val:ℤ) ∧ ((x i).val:ℤ) ≤ r
  have g := (x i).isLt
  omega

theorem projectedUnique {R r N : ℕ} [NeZero N] (hr : R ≤ r) (hN : 2*r+1 < N) :
    Function.Injective (fun x : Cluster R => Plus.pos (0 : Site N) (loc x)) := by
  intro x y h
  have h' : (⟨loc x,locInside hr x⟩ : ↥(Plus.box r)) = ⟨loc y,locInside hr y⟩ :=
    Plus.pos_inj hN 0 h
  exact locUnique R (congrArg Subtype.val h')

def Holds (K z : ℝ) (r R : ℕ) := ∀ x : Cluster R, z ≤ openPair K r (loc x)

theorem clusterDerivative {K h z : ℝ} {R r N : ℕ} [NeZero N]
    (hK : 0 < K) (hh : 0 < h) (hr : R ≤ r) (hN : 2*r+1 < N) (a : Holds K z r R) :
    (R:ℝ)^3 * (z-(torusMag N K h)^2) ≤ deriv (torusMag N K) h := by
  let d := fun x : Cluster R => Plus.pos (0 : Site N) (loc x)
  have i : Function.Injective d := projectedUnique hr hN
  have c : Fintype.card (Cluster R) = R^3 := by simp [Cluster]
  rw [magDerivative N hK hh]
  calc
    _ = ∑ _x : Cluster R, (z-(torusMag N K h)^2) := by
        simp only [sum_const,card_univ,c,nsmul_eq_mul,Nat.cast_pow]
    _ ≤ ∑ x : Cluster R, fieldTerm N hK hh (d x) := by
        refine sum_le_sum fun x _ => ?_
        exact (sub_le_sub (a x) le_rfl).trans (lowerTerm hK hh hN _ (locInside hr x))
    _ = ∑ y ∈ univ.image d, fieldTerm N hK hh y := (sum_image i.injOn).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => termPos hK hh v)

#print axioms locUnique
#print axioms locInside
#print axioms projectedUnique
#print axioms clusterDerivative

end Rev229
