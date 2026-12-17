import Tail214
namespace Pinned215
open Finset Filter
noncomputable section

def prob (a : ℝ) := (1+min 1 (max 0 a))/2

theorem clip_err (a b ε : ℝ) (h : 0≤b) (l : b≤1) (d : |a-b|≤ε) :
    0≤prob a ∧ prob a≤1 ∧ |prob a-(1+b)/2|≤ ε/2 := by
  rw [abs_le] at d
  unfold prob
  rcases le_total 0 a with t|t
  · rw [max_eq_right t]
    rcases le_total 1 a with x|x
    · rw [min_eq_left x,abs_le]
      exact ⟨by linarith,by linarith,by constructor <;> linarith⟩
    · rw [min_eq_right x,abs_le]
      exact ⟨by linarith,by linarith,by constructor <;> linarith⟩
  · rw [max_eq_left t,min_eq_right (by norm_num : (0:ℝ) ≤ 1),abs_le]
    exact ⟨by linarith,by linarith,by constructor <;> linarith⟩

theorem cylinder (n : ℕ) (q p : ℕ → ℝ) (e : ℝ)
    (h : ∀ i<n,0≤q i ∧ q i≤1 ∧ 0≤p i ∧ p i≤1 ∧ |q i-p i|≤e) :
    |(∏ i∈range n,q i)-(∏ i∈range n,p i)|≤n*e := by
  induction n with
  | zero => simp
  | succ n ih =>
    specialize ih (fun i hi => h i (by omega))
    obtain ⟨a,b,_,_,d⟩ := h n (by omega)
    have p0 (i : ℕ) (hi : i ∈ range n) := (h i (by have := mem_range.mp hi;omega)).2.2.1
    have p1 (i : ℕ) (hi : i ∈ range n) := (h i (by have := mem_range.mp hi;omega)).2.2.2.1
    have m := prod_nonneg p0
    have u := prod_le_one p0 p1
    rw [prod_range_succ,prod_range_succ,Nat.cast_succ,add_mul,one_mul,
      show (∏ i∈range n,q i)*q n-(∏ i∈range n,p i)*p n =
       ((∏ i∈range n,q i)-(∏ i∈range n,p i))*q n +
       (∏ i∈range n,p i)*(q n-p n) by ring]
    refine le_trans (abs_add _ _) ?_
    rw [abs_mul,abs_mul,abs_of_nonneg a,abs_of_nonneg m]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) b).trans ih)
      ((mul_le_of_le_one_left (abs_nonneg _) u).trans d)

theorem jointLimit {X : Type*} (m : X→ℝ) (s : X→ℕ→ℝ)
    (h : ∀ ε : ℝ,0<ε → ∀ᶠ N in atTop,∀ x,|s x N-m x|≤ε)
    (h1 : ∀ x,0≤m x ∧ m x≤1) (k : ℕ) (ε : ℝ) (e : 0<ε) :
    ∀ᶠ N in atTop, ∀ f : ℕ→X,
      |(∏ i∈range k,prob (s (f i) N))-(∏ i∈range k,(1+m (f i))/2)|≤k*(ε/2) := by
  filter_upwards [h ε e] with N hn f
  apply cylinder
  intro i _
  obtain ⟨l,r⟩ := h1 (f i)
  obtain ⟨a,b,c⟩ := clip_err _ _ _ l r (hn (f i))
  exact ⟨a,b,by linarith,by linarith,c⟩

theorem tailErrorSites (x y a b z u r : ℝ)
    (h : 0 ≤ x-a ∧ x-a ≤ z-b) (j : 0 ≤ y-u ∧ y-u ≤ z-b)
    (p : x ≤ r*y) (q : y ≤ r*x) (l : y ≤ 1) (k : x ≤ 1) (o : 1 ≤ r) :
    |a-u| ≤ z-b+(r-1) := by
  have v := sub_nonneg.mpr o
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left l v,mul_le_mul_of_nonneg_left k v]

#print axioms clip_err
#print axioms cylinder
#print axioms jointLimit
#print axioms tailErrorSites
end
end Pinned215
