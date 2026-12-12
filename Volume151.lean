import Defect151
open Finset Mirror150 Return150 Tile148 Pauli149 Words151 Real IsingPair150
open scoped BigOperators Matrix
noncomputable section
namespace Budget151
variable {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C]
variable {t q α z L : ℝ} {E : Finset (I × I)} {v : Config I → ℝ}

def balance (A : Mat I) (F N : C → Track I → ℝ) :=
  ∀ u : ℝ, |u|≤1 → ∀ c, BridgeBound A (fun w => u*F c w-u^2*N c w)
def count_bound (W : ℝ) (N : C → Track I → ℝ) :=
    ∀ w, (∑ c, N c w) ≤ W^2 * duration w

def interior (R : ℕ) (l : List I) (k : ℕ) (A : Mat I) (z W : ℝ)
    (F : C → Track I → ℝ) :=
  let S := pack plus (words R l) (k+1)
  let p := wt A z
  avg S p (fun j => ∑ c, F c j)/(W^2*avg S p duration)

theorem residual {A : Mat I} (pos : Positive A) (pv : ∀ i, 0<v i) (eig : A *ᵥ v=α • v)
    (hl : 0<L) (scale : α*z≤L)
    {R : ℕ} {l : List I} (root : IsRoot A l R z) (k : ℕ)
    (F N : C → Track I → ℝ) (W : ℝ) (hw : 1≤W)
    (tilt : balance A F N) (size : count_bound W N) :
    |interior R l k A z W F| ≤ (1+Fintype.card C * log (2*L))/W := by
  let S := pack plus (words R l) (k+1)
  let p := wt A z
  have nn : ∀ w, 0≤p w := fun w => mul_nonneg (pow_nonneg root.1.le _) (path_nn pos _ w)
  have len : ∀ w ∈ S, 1 ≤ w.length := fun w h =>
    le_trans (Nat.succ_pos k) (pack_bound R l (k+1) w h).1
  have mass : ∑ w ∈ S, p w=1 := exact_mass _ _ _ root _
  have et := elapsed nn mass len
  have wp := lt_of_lt_of_le zero_lt_one hw
  have cb (u : ℝ) (h : |u|≤1) :=
    combine (S:=S) (m:=duration) nn F N u (log (2*L)) W
      (fun c => one_class pos pv eig hl scale root k _ _ _ (tilt u h c)) (fun w _ => size w)
  have a : |1/W|≤1 := by rw [abs_of_pos (by positivity)]; exact (div_le_one wp).mpr hw
  exact normalize et wp (cb _ a) (cb _ (by rw [abs_neg]; exact a))

theorem from_ising (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (E : Finset (I × I)) (hd : ∀ i, degree E i ≤ 4)
    (l : List I) (all : ∀ i, i∈l) (nd : l.Nodup)
    (n : ℕ) (W : ℝ) (hw : 1≤W) :
    ∃ z, IsRoot (T t q E) l (n+2) z ∧ (∀ w, IsRoot (T t q E) l (n+2) w → w=z) ∧
    ∀ (k : ℕ) (F N : C → Track I → ℝ),
      balance (T t q E) F N → count_bound W N →
      |interior (n+2) l k (T t q E) z W F| ≤
        (1+Fintype.card C * log (2 * loss (q^(4+2)) (n+1)))/W := by
  obtain ⟨α,v,p⟩ := exists_pair t q ht lt (by linarith) E
  obtain ⟨z,r,uniq,low,high⟩ := certified p ht lt hq hc 4 hd n l all nd
  have ep : T t q E *ᵥ v = α • v := funext p.eigen
  have nn : Positive (T t q E) := fun i j => (entry_pos _ _ ht lt hq E i j).le
  have lp := lt_of_lt_of_le zero_lt_one (low.trans high)
  exact ⟨z,r,uniq,fun k F N => residual nn p.positive ep lp high r k F N W hw⟩

theorem cutoff_two (q : ℝ) : loss (q^(4+2)) (0+1) = 1+q^(12:ℕ) := by
  rw [loss,Return150.delta,pow_one,sub_sub_cancel,Stable.chance,inv_inv,←pow_mul]

#print axioms residual
#print axioms from_ising
#print axioms cutoff_two
end Budget151
