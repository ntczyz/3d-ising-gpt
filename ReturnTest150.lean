import ReturnChain150
import IsingPair150
open Finset Mirror150 Tile148 Pauli149 IsingPair150
open scoped Matrix BigOperators
noncomputable section
namespace Return150
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {t q α : ℝ} {E : Finset (I × I)} {h : Config I → ℝ}
def test (n : ℕ) (l : List I) (M : Mat I) (z : ℝ) :=
    process n (z • M) l plus plus

theorem vector_scale (eig : PositivePair t q E α h) (z : ℝ) (x : Config I) :
    ((z • T t q E) *ᵥ h) x = z*α*h x := by
  simp only [Matrix.mulVec,Matrix.dotProduct,Matrix.smul_apply,
    smul_eq_mul,mul_assoc,←mul_sum]
  exact congrArg (fun r => z*r) (eig.eigen x)

theorem below (eig : PositivePair t q E α h)
    (ht : 0<t) (lt : t<1) (hq : 1≤q) (n : ℕ) (l : List I) (all : ∀ i, i∈l) :
    test n l (T t q E) α⁻¹ ≤ 1 := by
  have u : Major (α⁻¹ • T t q E) h := by
    intro i
    rw [vector_scale eig,inv_mul_cancel eig.root.ne',one_mul]
  have pos : Positive (α⁻¹ • T t q E) := fun i j =>
    (mul_pos (inv_pos.mpr eig.root) (entry_pos _ _ ht lt hq E i j)).le
  have b := pass_major n pos (fun i => (eig.positive i).le) u l plus
  rw [scalar_read n _ l all h] at b
  apply le_of_mul_le_mul_right _ (eig.positive plus)
  rw [one_mul]
  exact b

theorem above (eig : PositivePair t q E α h)
    (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (D : ℕ) (hd : ∀ i, degree E i ≤ D)
    (n : ℕ) (l : List I) (all : ∀ i, i∈l) (nodup : l.Nodup)
    (L : ℝ) (hl : 1≤L) (len : 1 ≤ (1-(delta (q^(D+2)))^n)*L) :
    L ≤ test (n+1) l (T t q E) (L/α) := by
  let c := q^(D+2)
  let M := (L/α) • T t q E
  have ge : 0≤L := le_trans zero_le_one hl
  have actualStable (i : I) := actual t q ht lt hq hc E i (hd i)
  have st : ∀ i ∈ l, Stable M (changeAt i) c := fun i _ =>
    (actualStable i).scale (div_nonneg ge eig.root.le)
  have hev : T t q E *ᵥ h = α • h := funext eig.eigen
  have hb : ∀ i ∈ l, ∀ x, h x ≤ c*h (changeAt i x) := fun i _ =>
    (actualStable i).eigen (fun j => (eig.positive j).le) eig.root hev
  have supp : Supported M (fun _ => true) := by
    intro i j e
    contradiction
  have big : Minor M (fun _ => true) h L := by
    intro i _
    dsimp [M]
    rw [vector_scale eig,div_mul_cancel₀ _ eig.root.ne']
  have b := pass_minor n hl len l nodup st hb supp (fun i => (eig.positive i).le)
    big plus (retained l)
  rw [scalar_read _ _ _ all h] at b
  exact le_of_mul_le_mul_right b (eig.positive plus)

def loss (c : ℝ) (n : ℕ) := (1-delta c^n)⁻¹

theorem loss_spec (c : ℝ) (n : ℕ) :
    1 < loss c (n+1) ∨ (1=loss c (n+1) ∧ delta c=0) := by
  have d := range_delta c
  have f := pow_lt_one d.1 d.2 (Nat.succ_ne_zero n)
  rcases d.1.eq_or_lt with h|h
  · right
    rw [loss,←h,zero_pow (Nat.succ_ne_zero _),sub_zero,inv_one]
    exact ⟨rfl,rfl⟩
  · left
    rw [loss,←one_div,lt_div_iff (sub_pos.mpr f),one_mul]
    exact sub_lt_self _ (pow_pos h _)

theorem bracket (eig : PositivePair t q E α h)
    (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (D : ℕ) (hd : ∀ i, degree E i ≤ D)
    (n : ℕ) (l : List I) (all : ∀ i, i∈l) (nodup : l.Nodup) :
    let L := loss (q^(D+2)) (n+1)
    test (n+2) l (T t q E) α⁻¹ ≤ 1 ∧
    1 ≤ L ∧ L ≤ test (n+2) l (T t q E) (L/α) := by
  have d := range_delta (q^(D+2))
  have f := pow_lt_one d.1 d.2 (Nat.succ_ne_zero n)
  have hl : 1 ≤ loss (q^(D+2)) (n+1) :=
    (loss_spec _ _).elim le_of_lt (fun h => h.1.le)
  refine ⟨below eig ht lt hq _ _ all,hl,
    above eig ht lt hq hc D hd _ l all nodup _ hl ?_⟩
  rw [loss,mul_inv_cancel (sub_pos.mpr f).ne']

#print axioms below
#print axioms above
#print axioms bracket
end Return150

