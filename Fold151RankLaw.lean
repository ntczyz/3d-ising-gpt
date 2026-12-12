import Fold151RankCover
import Words151RankGap

open Finset Tile148 Bridge151 Words151Rank Pauli149 Words151 IsingPair150 Return150 Mirror150
open scoped BigOperators
noncomputable section
namespace Fold151Rank
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {m R k b : ℕ} {l : List I} {t q α z L : ℝ} {E : Finset (I × I)}
variable {h : Config I → ℝ}
local notation "X" => Config I

/-- Each offset of a translated block is an injection of the possible centers.
    The number of centers can vary with the true length. -/
def BlockTest (G : Graph (Slab m I) (Links m E)) (b : ℕ) (Y : List X → ℝ) :=
  ∃ (r : ℕ) (v : Fin b → Fin r → Slab m I) (f : Fin r → Config (Slab m I) → ℝ),
    (∀ j, Function.Injective (v j)) ∧ (∀ p x, |f p x|≤1) ∧
      ∀ x, Y (word x) = ∑ p, (f p x - localMean G (block v p) (f p) x)

theorem at_length (ht : 0<t) (lt : t<1) (hq : 0<q)
    (all : ∀ i, i∈l) (hz : 0≤z) (R k m : ℕ) (Y : List X → ℝ)
    (hy : BlockTest (slabGraph t q ht lt hq E m) b Y) :
    |∑ w ∈ (pack plus (words R l) (k+1)).filter (fun w => w.length=m+1),
       law (T t q E) z w * Y w| ≤
    2*b*∑ w ∈ (pack plus (words R l) (k+1)).filter (fun w => w.length=m+1),
       law (T t q E) z w * value l w := by
  obtain ⟨r,v,f,inj,hf,actual⟩ := hy
  have u := error_sum all R (k+1) (slabGraph t q ht lt hq E m) v inj f hf
  have ed : lawSet l R (k+1) m = accepted l R (k+1) m := by
    ext x
    simp only [lawSet,accepted,Words151Rank.allowed,mem_filter]
  rw [Fintype.card_fin,ed] at u
  have len (x : Config (Slab m I)) : (word x).length=m+1 := by simp [Bridge151.word]
  rw [selected_sum,selected_sum]
  simp only [law,len,←slab_weight t q ht lt hq,actual,mul_assoc,←mul_sum,
    abs_mul,abs_of_nonneg (pow_nonneg hz (m+1))]
  rw [mul_left_comm (b:ℝ) (z^(m+1)),mul_left_comm (2:ℝ) (z^(m+1))]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hz _)
  rw [←mul_assoc]
  exact u

theorem error_total (ht : 0<t) (lt : t<1) (hq : 0<q)
    (all : ∀ i, i∈l) (hz : 0≤z) (R k : ℕ) (Y : List X → ℝ)
    (hy : ∀ m, BlockTest (slabGraph t q ht lt hq E m) b Y) :
    |total (T t q E) z R l (k+1) Y| ≤
      2*b*total (T t q E) z R l (k+1) (value l) := by
  let N := (k+1)*R^l.length
  have len (w : List X) (hw : w ∈ pack plus (words R l) (k+1)) :
      1 ≤ w.length ∧ w.length ≤ N := by
    obtain ⟨u,w'⟩ := pack_bound R l _ _ hw
    exact ⟨by omega,w'⟩
  rw [total,total,by_length _ N _ len,by_length _ N
      (fun w => law (T t q E) z w * value l w) len,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (fun m _ => at_length ht lt hq all hz R k m Y (hy m)))

theorem block_average (eig : PositivePair t q E α h)
    (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (D : ℕ) (hd : ∀ i, degree E i ≤ D) (nd : l.Nodup) (all : ∀ i, i∈l)
    (R k : ℕ) (hz : 0<z) (root : test R l (T t q E) z = 1) (upper : α*z≤L)
    (Y : List X → ℝ) (hy : ∀ m, BlockTest
      (slabGraph t q ht lt (zero_lt_one.trans_le hq) E m) b Y) :
    |total (T t q E) z R l (k+1) Y| / total (T t q E) z R l (k+1) span ≤
      2*b*budget (factor q D) L := by
  have v := error_total ht lt (zero_lt_one.trans_le hq) all hz.le R k Y hy
  have p := physical_kernel eig ht lt hq hc D hd nd
  have k0 : 0<k+1 := Nat.succ_pos _
  have w := span_pos p.pos hz k0 root
  have j := physical_mean eig ht lt hq hc D hd nd k0 hz root upper
  refine (div_le_div_of_nonneg_right v w.le).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left j (by positivity)

#print axioms at_length
#print axioms error_total
#print axioms block_average
end Fold151Rank
