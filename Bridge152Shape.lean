import Bridge152Marginal
open scoped BigOperators
open Finset Tile148 Pauli149 Mirror150 Return150 Words151 Words151Rank Fold151Rank Restart151 Bridge151
noncomputable section
namespace Bridge152
open Classical
variable {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
variable {A : Finset I} {u w : List I}

abbrev Shape (I : Type*) := ∀ m, Fin (m+1) → Finset (Slab (m+1) I)

def offsets {b : ℕ} (C : Finset (Fin b × I)) : Shape I :=
  fun _ s => C.image (fun e => (s+(e.1.val : Fin _),e.2))

theorem offsets_subset {b : ℕ} (C : Finset (Fin b × I)) (h : ∀ i∈C, i.2∈A)
    (m : ℕ) (s : Fin (m+1)) : offsets C m s ⊆ band b s A := by
  intro x hx
  obtain ⟨e,he,rfl⟩ := mem_image.mp hx
  exact mem_product.mpr ⟨mem_image.mpr ⟨e.1,mem_univ _,rfl⟩,h _ he⟩

theorem fill_smaller {S : Type*} [DecidableEq S] {C D : Finset S} (h : C ⊆ D)
    (x : Config S) (z : Config C) :
    ∃ t : Config D, fill C x z = fill D x t := by
  refine ⟨fun i => fill C x z i.val,?_⟩
  funext i
  by_cases a : i∈D
  · simp [fill,a]
  · simp [fill,a,show i∉C from fun g => a (h g)]

variable {t q z : ℝ} {b : ℕ}

theorem prior_density (ht : 0<t) (lt : t<1) (hq : 0<q)
    (E : Finset (I × I)) (R k : ℕ) (l : List I) (z : ℝ) (x : States m I) :
    prob (T t q E) z R k l m x =
    if good l R (k+1) x then W (torus t q ht lt hq E m) x *
      (z^(m+1)/total (T t q E) z R l (k+1) span) else 0 := by
  unfold prob
  split
  · rename_i h
    rw [actual h,Fold151Rank.law,show (track x).length=m+1 by simp [track]]
    ring
  rfl

theorem good_integral (all : ∀ i, i ∈ u++w) (skip : ∀ i ∈ A, i ∉ u)
    (ht : 0<t) (lt : t<1) (hq : 0<q)
    (E : Finset (I × I)) (R k : ℕ) (z : ℝ) {s : Fin (m+1)}
    {C : Finset (Slab (m+1) I)} (sub : C ⊆ band b s A)
    (f : States m I → ℝ) :
    let G := torus t q ht lt hq E m
    let p := prob (T t q E) z R k (u++w) m
    ∑ x, (if clear u b s x then p x else 0) * (f x - localMean G C f x) = 0 := by
  intro G p
  let c := z^(m+1)/total (T t q E) z R (u++w) (k+1) span
  let a (x : States m I) := if good (u++w) R (k+1) x ∧ clear u b s x then c else 0
  have ext (x : States m I) (v : Config C) : a (fill _ x v) = a x := by
    obtain ⟨y,h⟩ := fill_smaller sub x v
    rw [h]
    dsimp only [a]
    simp only [clear_same skip]
    by_cases u0 : clear u b s x
    · have eq : good (u++w) R (k+1) x ↔ good (u++w) R (k+1) (fill _ x y) :=
        pack_same all (ranks_same skip w b s x y u0)
      simp [eq]
    simp [u0]
  refine Eq.trans (sum_congr rfl ?_) (event_identity G C f a ext)
  intro x _
  dsimp only [a,p,c,G]
  rw [prior_density ht lt hq]
  by_cases hh : clear u b s x <;> by_cases hg : good (u++w) R (k+1) x <;> simp [hh,hg]

theorem one_tv (all : ∀ i, i ∈ u++w) (skip : ∀ i ∈ A, i ∉ u)
    (ht : 0<t) (lt : t<1) (hq : 1≤q)
    (E : Finset (I × I)) {R : ℕ} (root : IsRoot (T t q E) (u++w) R z) (k : ℕ)
    {s : Fin (m+1)} {C : Finset (Slab (m+1) I)} (sub : C ⊆ band b s A) :
    let G := torus t q ht lt (zero_lt_one.trans_le hq) E m
    let p := prob (T t q E) z R k (u++w) m
    (∑ x, |p x - after G C p x|) ≤ 2 * ∑ x, p x * cost u b s x := by
  intro G p
  let f := witness G C p
  have nn : Positive (T t q E) := fun i j => (entry_pos t q ht lt hq E i j).le
  rw [←dual,←sub_zero (∑ x, _),←good_integral all skip ht lt (zero_lt_one.trans_le hq) E R k z sub f,
    ←sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro x _
  have pn : 0≤p x := prob_nonneg nn root k m x
  change p x * (f x-localMean G C f x) -
    (if clear u b s x then p x else 0)*(f x-localMean G C f x) ≤ 2 * (p x * cost u b s x)
  split
  · rw [sub_self]
    exact mul_nonneg (by norm_num) (mul_nonneg pn (sum_nonneg (fun _ _ => hit_nn _ _)))
  · rename_i bad
    rw [zero_mul,sub_zero,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ pn
    have hf : ∀ x, |f x|≤1 := witness_norm _ _ _
    have h := mean_bounded G C hf x
    linarith [(abs_le.mp (hf x)).2,(abs_le.mp h).1,charged bad]

#print axioms prior_density
#print axioms good_integral
#print axioms one_tv
end Bridge152
