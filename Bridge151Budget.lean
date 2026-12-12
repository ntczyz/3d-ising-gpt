import Bridge151Color
import Gibbs151
open scoped BigOperators
open Finset Tile148 Pauli149 Mirror150 Return150 Budget151 Real
noncomputable section
namespace Bridge151
variable {I : Type*} [Fintype I] [DecidableEq I] {r : ℕ} {p : I → ℕ × ℕ}

abbrev Region (I : Type*) := ∀ m, Finset (Slab m I)
abbrev Test (I : Type*) := ∀ m, Config (Slab m I) → Slab m I → ℝ

def value (K t : ℝ) (ht : 0<t) (lt : t<1) (E : Finset (I × I))
    (p : I → ℕ × ℕ) (D : Region I) (g : Test I) (m : ℕ) (c : Color r) (w : Track I) :=
  observation K (slabGraph t (exp K) ht lt (exp_pos _) E m)
    (centers p (D m) c) (fun x i => g m x i.val) w

def sums (K t : ℝ) (ht : 0<t) (lt : t<1) (E : Finset (I × I))
    (p : I → ℕ × ℕ) (D : Region I) (g : Test I) (c : Color r) (w : Track I) :=
  value K t ht lt E p D g (w.length-1) c w

def counts (p : I → ℕ × ℕ) (D : Region I) (c : Color r) (w : Track I) : ℝ :=
  (centers p (D (w.length-1)) c).card

theorem word_length {m : ℕ} (x : Config (Slab m I)) : (word x).length-1 = m := by
  simp [word]

theorem colored (K t : ℝ) (ht : 0<t) (lt : t<1)
    (E : Finset (I × I)) (inj : Function.Injective p) (edges : adjacency p E)
    (hr : 1≤r) (D : Region I) (g : Test I)
    (locality : ∀ m, Local p r (D m) (g m))
    (hg : ∀ m x, ∀ i ∈ D m, |g m x i|≤1) :
    Colored (C:=Color r) K t ht lt E (sums K t ht lt E p D g) (counts p D) := by
  intro c m
  refine ⟨centers p (D m) c,fun x i => g m x i.val,
    independent_set t (exp K) ht lt (exp_pos _) (colors_horizontal inj hr edges (D m) c)
      (colors_vertical inj hr (D m) c),
    colors_external inj (D m) c (locality m),?_,?_,?_⟩
  · exact fun x i => hg m x _ (mem_filter.mp i.property).1
  · intro x
    rw [sums,word_length x]
    simp only [value,observation,extract_word]
  · intro x
    rw [counts,word_length x]

theorem bound_count (p : I → ℕ × ℕ) (r : ℕ) (D : Region I)
    (W : ℝ) (size : (Fintype.card I : ℝ) ≤ W^2) :
    count_bound (C:=Color r) W (counts p D) := by
  intro w
  simp only [counts,←Nat.cast_sum,count,duration]
  let m := w.length-1
  have h : ((D m).card : ℝ) ≤ (Fintype.card (Slab m I) : ℝ) :=
    Nat.cast_le.mpr (card_le_univ _)
  refine h.trans ?_
  unfold Slab
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,mul_comm]
  exact mul_le_mul size (Nat.cast_le.mpr (Nat.sub_le _ _)) (Nat.cast_nonneg _) (sq_nonneg _)

theorem two_step_local (K t : ℝ) (hk : 0≤K) (ht : 0<t) (lt : t<1)
    (hc : compatible (exp K) t) (E : Finset (I × I)) (hd : ∀ i, degree E i ≤ 4)
    (l : List I) (all : ∀ i, i∈l) (nd : l.Nodup)
    (W : ℝ) (hw : 1≤W) (size : (Fintype.card I : ℝ) ≤ W^2)
    (inj : Function.Injective p) (edges : adjacency p E) (hr : 1≤r) :
    ∃ z, IsRoot (T t (exp K) E) l 2 z ∧ (∀ w, IsRoot (T t (exp K) E) l 2 w → w=z) ∧
    ∀ (k : ℕ) (D : Region I) (g : Test I),
      (∀ m, Local p r (D m) (g m)) → (∀ m x, ∀ i ∈ D m, |g m x i|≤1) →
      |Budget151.interior (C:=Color r) 2 l k (T t (exp K) E) z W
        (sums K t ht lt E p D g)| ≤
        (1+((r+1:ℕ):ℝ)^3 * log (2 * (1 + exp (12*K))))/W := by
  obtain ⟨z,eq,unique,h⟩ := Budget151.two_step (C:=Color r) K t hk ht lt hc E hd l all nd W hw
  refine ⟨z,eq,unique,?_⟩
  intro k D g localBound hg
  have b := h k _ _ (colored K t ht lt E inj edges hr D g localBound hg) (bound_count p r D W size)
  rw [number,Nat.cast_pow] at b
  exact b

#print axioms colored
#print axioms bound_count
#print axioms two_step_local
end Bridge151
