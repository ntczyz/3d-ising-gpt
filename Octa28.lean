import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Octa28
open scoped BigOperators

-- k+1 is the cube-root distance bin. The two cap surfaces have O(k^4) bonds.
def width (k : ℕ) : ℝ := k+1
structure Geometry (ι κ : Type*) where
  bins : ℕ → ℕ
  strip : ℕ → ℕ → Finset ι
  caps : ℕ → ι → Finset κ
  depth : ℕ → ι → ℝ
  cov : ℕ → ι → κ → ℝ
  loss : ℕ → ι → ℝ

structure Budget where
  side : ℝ
  capCount : ℝ
  covBound : ℝ
  stripCount : ℝ
  binCount : ℝ
  rim : ℝ
  pos : 0≤side ∧ 0≤capCount ∧ 0≤covBound ∧ 0≤stripCount ∧ 0≤binCount ∧ 0≤rim

def Budget.localCost (b : Budget) (K : ℝ) := b.side + K*b.capCount*b.covBound
def Budget.cost (b : Budget) (K : ℝ) := b.rim+b.binCount*b.stripCount*b.localCost K

-- Inputs at the level of actual finite collections and individual bonds.
structure Hyp {ι κ : Type*} (g : Geometry ι κ) (b : Budget) (K : ℝ)
    (G : ℕ → ℝ) (limit : ℝ) : Prop where
  bins : ∀ (n : ℕ) (v : ℝ), 0<n → 1≤v → (n:ℝ)≤v^3 → (g.bins n:ℝ)≤b.binCount*v
  strips : ∀ n k, 0<n → k<g.bins n →
    ((g.strip n k).card:ℝ)≤ b.stripCount*n*width k^2
  depth : ∀ n k i, 0<n → k<g.bins n → i∈g.strip n k → width k^3 ≤ g.depth n i
  caps : ∀ n k i, 0<n → k<g.bins n → i∈g.strip n k →
    ((g.caps n i).card:ℝ) ≤ b.capCount*width k^4
  cov : ∀ n k i f, 0<n → k<g.bins n → i∈g.strip n k → f∈g.caps n i →
    g.cov n i f*(g.depth n i)^2 ≤ b.covBound
  localized : ∀ n k i, 0<n → k<g.bins n → i∈g.strip n k →
    |g.loss n i| ≤ b.side/(width k)^2+K*∑ f ∈ g.caps n i, g.cov n i f
  area : ∀ n, 0<n → |G n-limit| * (n:ℝ)^2 ≤ b.rim*n+
    ∑ k ∈ Finset.range (g.bins n), ∑ i ∈ g.strip n k, |g.loss n i|


variable {ι κ : Type*} {g : Geometry ι κ} {b : Budget} {K limit : ℝ} {G : ℕ → ℝ}
theorem local_bound (H : Hyp g b K G limit) (hK : 0≤K)
    (n k : ℕ) (i : ι) (hn : 0<n) (hk : k<g.bins n) (hi : i∈g.strip n k) :
    |g.loss n i| ≤ b.localCost K/(width k)^2 := by
  let w := width k
  have wp : 0<w := by dsimp [w,width]; positivity
  have hd : w^3≤g.depth n i := H.depth n k i hn hk hi
  have ds : 0<g.depth n i := (show 0<w^3 by positivity).trans_le hd
  have hd2 : w^6 ≤ (g.depth n i)^2 := by
    nlinarith only [mul_self_le_mul_self (show 0≤w^3 by positivity) hd]
  have per (f) (hf : f∈g.caps n i) : g.cov n i f ≤ b.covBound/w^6 := by
    exact ((le_div_iff (sq_pos_of_pos ds)).2 (H.cov n k i f hn hk hi hf)).trans
      (div_le_div_of_nonneg_left b.pos.2.2.1 (by positivity) hd2)
  have s := Finset.sum_le_sum per
  simp only [Finset.sum_const, nsmul_eq_mul] at s
  have cs := (s.trans (mul_le_mul_of_nonneg_right (H.caps n k i hn hk hi)
    (show 0≤b.covBound/w^6 from div_nonneg b.pos.2.2.1 (by positivity))))
  calc
    _ ≤ b.side/w^2+K*∑ f ∈ g.caps n i, g.cov n i f := H.localized n k i hn hk hi
    _ ≤ b.side/w^2+K*((b.capCount*w^4)*(b.covBound/w^6)) :=
      add_le_add_left (mul_le_mul_of_nonneg_left cs hK) _
    _ = _ := by change _ = b.localCost K/w^2; unfold Budget.localCost; field_simp [wp.ne']; ring

theorem area_bound (H : Hyp g b K G limit) (hK : 0≤K) (n : ℕ) (hn : 0<n) :
    |G n-limit| * (n:ℝ)^2 ≤ (b.rim+(g.bins n:ℝ)*b.stripCount*b.localCost K)*n := by
  have hl : 0≤b.localCost K := add_nonneg b.pos.1
    (mul_nonneg (mul_nonneg hK b.pos.2.1) b.pos.2.2.1)
  have per (k) (hk : k∈Finset.range (g.bins n)) :
      (∑ i ∈ g.strip n k, |g.loss n i|) ≤ b.stripCount*n*b.localCost K := by
    have h := Finset.sum_le_sum (fun i hi => local_bound H hK n k i hn (Finset.mem_range.mp hk) hi)
    simp only [Finset.sum_const,nsmul_eq_mul] at h
    have wp : 0<width k := by unfold width; positivity
    calc
      _ ≤ _ := h
      _ ≤ (b.stripCount*n*width k^2)*(b.localCost K/width k^2) :=
        mul_le_mul_of_nonneg_right (H.strips n k hn (Finset.mem_range.mp hk))
          (div_nonneg hl (sq_nonneg _))
      _ = _ := by field_simp [wp.ne']; ring
  have s := Finset.sum_le_sum per
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at s
  linarith [H.area n hn,s,show (b.rim+(g.bins n:ℝ)*b.stripCount*b.localCost K)*n =
    b.rim*n+g.bins n*(b.stripCount*n*b.localCost K) by ring]

theorem bounded_future (u g : ℕ → ℝ) (a d M : ℝ)
    (step : ∀ j, 2*u j=g j+u (j+1)) (band : ∀ j, |g j-a|≤d)
    (bounded : ∀ j, |u j-a|≤M) : |u 0-a|≤d := by
  by_contra hn
  have gap : 0 < |u 0-a| - d := by linarith [lt_of_not_ge hn]
  have grow (j : ℕ) : |u 0-a| + j*(|u 0-a| - d)≤ |u j-a| := by
    induction j with
    | zero => simp
    | succ j ih =>
      have eq : 2*(u j-a)=(g j-a)+(u (j+1)-a) := by linarith [step j]
      have ht := abs_add (g j-a) (u (j+1)-a)
      rw [←eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at ht
      push_cast
      nlinarith [band j,mul_nonneg (Nat.cast_nonneg j) gap.le]
  obtain ⟨j,hj⟩ := exists_nat_gt (M/(|u 0-a| - d))
  have ht := (div_lt_iff gap).1 hj
  linarith [grow j,bounded j,abs_nonneg (u 0-a)]

theorem future_band (H : Hyp g b K G limit) (hK : 0≤K) (R : ℕ) (hr : 0<R)
    (r : ℝ) (h1 : 1≤r) (cube : r^3=R) (j : ℕ) :
    |G (2^j*R)-limit| ≤ b.cost K/r^2 := by
  let n := 2^j*R
  let z : ℝ := 2^j
  have hn : 0<n := Nat.mul_pos (by positivity) hr
  have hz : 1≤z := one_le_pow_of_one_le (by norm_num) _
  have hzc : (n:ℝ)=z*r^3 := by dsimp [n,z]; push_cast; rw [cube]
  have hc : (n:ℝ)≤(z*r)^3 := by
    rw [hzc,mul_pow]
    have bound : z ≤ z^3 := by nlinarith [sq_nonneg (z-1),mul_nonneg (sub_nonneg.mpr hz) (sq_nonneg z)]
    exact mul_le_mul_of_nonneg_right bound (by positivity)
  have zr : 1≤z*r := by nlinarith only [hz,h1,mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr h1)]
  have m := H.bins n (z*r) hn zr hc
  have hl : 0≤b.localCost K := add_nonneg b.pos.1
    (mul_nonneg (mul_nonneg hK b.pos.2.1) b.pos.2.2.1)
  have strips := mul_le_mul_of_nonneg_right m (mul_nonneg b.pos.2.2.2.1 hl)
  have area := area_bound H hK n hn
  have sn : 0<(n:ℝ) := by exact_mod_cast hn
  have cancel : |G n-limit| * n ≤ b.rim+(g.bins n:ℝ)*b.stripCount*b.localCost K := by
    apply (le_of_mul_le_mul_right _ sn)
    nlinarith only [area]
  have fin : |G n-limit| * n ≤ b.cost K*(z*r) := by
    unfold Budget.cost
    linarith only [cancel,strips,mul_nonneg b.pos.2.2.2.2.2 (sub_nonneg.mpr zr)]
  change |G n-limit| ≤ b.cost K/r^2
  apply (le_div_iff (sq_pos_of_pos (by linarith))).2
  apply (le_of_mul_le_mul_right _ (show 0<z*r by positivity))
  rw [hzc] at fin
  nlinarith only [fin]

theorem pressure (H : Hyp g b K G limit) (hK : 0≤K) (R : ℕ) (hr : 0<R)
    (r p : ℝ) (h1 : 1≤r) (cube : r^3=R) (Q : ℕ → ℝ)
    (dyad : ∀ n : ℕ, 0<n → G n=4*n*(Q (2*n)-Q n))
    (bounded : ∃ M : ℝ, ∀ n : ℕ, 0<n → |2*n*(p-Q n)-limit|≤M) :
    |p-(2*Q (2*R)-Q R)| * r^5 ≤ b.cost K := by
  let n (j : ℕ) := 2^j*R
  let u (j : ℕ) := 2*(n j:ℝ)*(p-Q (n j))
  have hn (j) : 0<n j := Nat.mul_pos (by positivity) hr
  have rec (j) : n (j+1)=2*n j := by dsimp [n]; rw [pow_succ]; ring
  have step (j) : 2*u j=G (n j)+u (j+1) := by
    dsimp [u]; rw [rec,dyad _ (hn j)]; push_cast; ring
  obtain ⟨M,hM⟩ := bounded
  have band := future_band H hK R hr r h1 cube
  have uf := bounded_future u (fun j => G (n j)) limit (b.cost K/r^2) M step band
    (fun j => hM _ (hn j))
  have gf := band 0
  have he : 2*(R:ℝ)*(p-(2*Q (2*R)-Q R))=(u 0-limit)-(G R-limit) := by
    dsimp [u,n]; rw [dyad _ hr]; ring
  have diff := abs_sub (u 0-limit) (G R-limit)
  rw [←he,abs_mul,abs_of_pos (by positivity : 0<2*(R:ℝ))] at diff
  simp only [pow_zero,one_mul] at gf
  have val : (2*(R:ℝ))*|p-(2*Q (2*R)-Q R)| ≤ 2*(b.cost K/r^2) := by linarith
  have hv := mul_le_mul_of_nonneg_right val (sq_nonneg r)
  have hpow : r^2 ≠ 0 := ne_of_gt (sq_pos_of_pos (by linarith))
  have er : (2*(b.cost K/r^2))*r^2=2*b.cost K  := by field_simp [hpow]
  rw [er] at hv
  rw [←cube] at hv
  nlinarith only [hv]
-- Reduce the strip-cardinality hypothesis to actual one-level cardinalities.
-- Duplicate counting at intersecting faces is allowed by the covering inequality.
theorem strip_from_levels {α : Type*} (R k A : ℕ) (strip : Finset α)
    (level : ℕ → Finset α)
    (cover : strip.card ≤ ∑ j ∈ Finset.range ((k+2)^3-(k+1)^3), (level j).card)
    (thin : ∀ j∈Finset.range ((k+2)^3-(k+1)^3), (level j).card≤A*R) :
    strip.card ≤ 7*A*R*(k+1)^2 := by
  have h := Finset.sum_le_sum thin
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  have length : (k+2)^3-(k+1)^3 ≤ 7*(k+1)^2 := by
    have he : (k+2)^3=(k+1)^3+(3*k^2+9*k+7) := by ring
    rw [he, Nat.add_sub_cancel_left]
    nlinarith
  have hh := Nat.mul_le_mul_right (A*R) length
  calc
    _ ≤ _ := cover.trans h
    _ ≤ _ := hh
    _ = _ := by ring
end Octa28
