import WordCount105
import PathSqueeze105
namespace WalkSum105
open BigOperators
noncomputable section

def negBin (d J : ℕ) (x : ℝ) :=
  ∑ k∈Finset.range (J+1), ((d+k).choose k:ℝ)*x^k

theorem pascal (d J : ℕ) (x : ℝ) :
    (1-x)*negBin (d+1) J x =
    negBin d J x - ((d+1+J).choose J:ℝ)*x^(J+1) := by
  induction J with
  | zero => simp [negBin]
  | succ j ih =>
    have ext (e : ℕ) : negBin e (j+1) x=negBin e j x+((e+(j+1)).choose (j+1):ℝ)*x^(j+1) := by
      simp only [negBin,Finset.sum_range_succ (n:=j+1)]
    have id : ((d+1+(j+1)).choose (j+1):ℝ)=((d+(j+1)).choose (j+1):ℝ)+((d+1+j).choose j:ℝ) := by
      have e : d+1+j=d+(j+1) := by omega
      rw [show d+1+(j+1)=(d+(j+1))+1 by omega,Nat.choose_succ_succ,e]
      push_cast; ring
    rw [ext,ext,mul_add,ih,pow_succ (n:=j+1),id]
    ring

theorem negative_binomial_bound (d J : ℕ) (x : ℝ) (hx : 0≤x) (h1 : x<1) :
    negBin d J x≤((1-x)⁻¹)^(d+1) := by
  have pos : 0<1-x := sub_pos.mpr h1
  induction d with
  | zero =>
    simp only [negBin,zero_add,Nat.choose_self,Nat.cast_one,one_mul,pow_one]
    exact (sum_le_tsum _ (fun _ _ => pow_nonneg hx _) (summable_geometric_of_lt_one hx h1)) |>.trans_eq
      (tsum_geometric_of_lt_one hx h1)
  | succ d ih =>
    rw [pow_succ,←div_eq_mul_inv]
    apply (le_div_iff pos).2
    rw [mul_comm,pascal]
    exact (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx _))).trans ih

theorem slots (d k : ℕ) : (d+1).choose k ≤ (d+k).choose k := by
  cases k with
  | zero => simp
  | succ j => exact Nat.choose_le_choose _ (by omega)

def monoWeight (d J : ℕ) (u : ℝ) :=
  ∑ k∈Finset.range (J+1), ((d+k).choose k:ℝ)*u^k*(Return100.returning k).card

theorem mono_bound (d J : ℕ) (u : ℝ) (hu : 0≤u) (tiny : 4*u<1) (enough : d+1≤J) :
    monoWeight d J u ≤ CoreLimit105.core (d+1) u + PathSqueeze105.repeated (d+1) u := by
  let I := Finset.range (J+1)
  let c := fun k : ℕ => ((d+1).choose k:ℝ)
  let a := fun k : ℕ => ((d+k).choose k:ℝ)
  let r := fun k : ℕ => ((Return100.returning k).card:ℝ)
  have co : CoreLimit105.core (d+1) u=∑ k∈I,c k*u^k*r k := by
    apply tsum_eq_sum
    intro k hk
    have lt : d+1<k := by simp [I] at hk; omega
    simp [c,CoreLimit105.coeff,Nat.choose_eq_zero_of_lt lt]
  have bin : ∑ k∈I,c k*(4*u)^k=(1+4*u)^(d+1) := by
    have sub : Finset.range (d+1+1)⊆I := Finset.range_mono (by omega)
    rw [← Finset.sum_subset sub (fun i _ hi => by
      have lt : d+1<i := by simp at hi; omega
      simp [c,CoreLimit105.coeff,Nat.choose_eq_zero_of_lt lt])]
    rw [add_comm (1:ℝ),add_pow]
    simp [c,mul_comm]
  have err (k : ℕ) : a k*u^k*r k-c k*u^k*r k ≤ a k*(4*u)^k-c k*(4*u)^k := by
    have h : c k≤a k := by dsimp [c,a]; exact_mod_cast slots d k
    have z : r k ≤ 4^k := by dsimp [r]; exact_mod_cast CoreLimit105.count_le k
    have b := mul_le_mul_of_nonneg_left z (mul_nonneg (sub_nonneg.mpr h) (pow_nonneg hu k))
    rw [mul_pow]; linarith only [b]
  have le := Finset.sum_le_sum (s:=I) (fun i _ => err i)
  simp only [Finset.sum_sub_distrib,bin] at le
  have nb := negative_binomial_bound d J (4*u) (by positivity) tiny
  change (∑ k∈I,a k*(4*u)^k)≤_ at nb
  rw [co,PathSqueeze105.repeated,PathSqueeze105.whole]
  change (∑ k∈I,a k*u^k*r k)≤_
  linarith

def row (d J p : ℕ) (u : ℝ) :=
  (ThinPaths105.words d p:ℝ)*u^(2*p)*monoWeight (d+2*p) J u

theorem row_cap (d J p : ℕ) (u : ℝ) (hu : 0≤u) (tiny : 4*u<1) :
    row d J p u ≤ PathSqueeze105.whole (d+1) u *
      (PathSqueeze105.back (d+1) u)^p := by
  have cap : monoWeight (d+2*p) J u≤negBin (d+2*p) J (4*u) := by
    apply Finset.sum_le_sum
    intro k _
    have r : ((Return100.returning k).card:ℝ)≤4^k := by exact_mod_cast CoreLimit105.count_le k
    rw [mul_pow]
    have s := mul_le_mul_of_nonneg_left r (show 0≤(((d+2*p+k).choose k:ℝ)*u^k) by positivity)
    linarith only [s]
  have neg := cap.trans (negative_binomial_bound _ _ _ (by positivity) tiny)
  have n : (ThinPaths105.words d p:ℝ) ≤ (2*((d:ℝ)+2))^p := by exact_mod_cast ThinPaths105.number_bound d p
  have a := mul_le_mul n (le_refl (u^(2*p))) (pow_nonneg hu _) (by positivity)
  have bound := mul_le_mul a neg (by unfold monoWeight; positivity) (by positivity)
  refine bound.trans_eq ?_
  dsimp [PathSqueeze105.whole,PathSqueeze105.back]
  push_cast
  rw [show d+2*p+1=(d+1)+2*p by omega,pow_add,div_eq_mul_inv]
  simp only [mul_pow,pow_mul,show (d:ℝ)+1+1=d+2 by ring]
  ring

theorem rectangle (d J P : ℕ) (u : ℝ) (hu : 0≤u) (tiny : 4*u<1) (enough : d+1≤J)
    (small : PathSqueeze105.back (d+1) u<1) :
    ∑ p∈Finset.range (P+1),row d J p u ≤
    CoreLimit105.core (d+1) u + PathSqueeze105.repeated (d+1) u +
    PathSqueeze105.whole (d+1) u * (PathSqueeze105.back (d+1) u / (1-PathSqueeze105.back (d+1) u)) := by
  let q := PathSqueeze105.back (d+1) u
  let h := PathSqueeze105.whole (d+1) u
  have q0 : 0≤q := by dsimp [q,PathSqueeze105.back]; positivity
  have h0 : 0≤h := by dsimp [h,PathSqueeze105.whole]; exact pow_nonneg (inv_nonneg.mpr (by linarith)) _
  have zero : row d J 0 u≤CoreLimit105.core (d+1) u+PathSqueeze105.repeated (d+1) u := by
    simpa [row,ThinPaths105.words] using mono_bound d J u hu tiny enough
  have rem : ∑ p∈Finset.range P,row d J (p+1) u ≤ h*(q/(1-q)) := by
    have terms := Finset.sum_le_sum (s:=Finset.range P) (fun i _ => row_cap d J (i+1) u hu tiny)
    change _≤∑ i∈Finset.range P,h*q^(i+1) at terms
    rw [←Finset.mul_sum] at terms
    apply terms.trans
    apply mul_le_mul_of_nonneg_left _ h0
    simp only [pow_succ,←Finset.sum_mul]
    have z := sum_le_tsum (Finset.range P) (fun i _ => pow_nonneg q0 i) (summable_geometric_of_lt_one q0 small)
    rw [div_eq_mul_inv,mul_comm q] 
    exact mul_le_mul_of_nonneg_right (by simpa [tsum_geometric_of_lt_one q0 small] using z) q0
  rw [Finset.sum_range_succ']
  linarith

end
end WalkSum105





