import Fold151RankBlock
import Tail151
open scoped BigOperators
open Finset Tile148 Pauli149 Mirror150 Return150 Words151 Words151Rank Fold151Rank Restart151 Bridge151
noncomputable section
namespace Bridge152

variable {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
abbrev States (m : ℕ) (I : Type*) := Config (Slab (m+1) I)
def track (x : States m I) : List (Config I) := List.ofFn (slice x)
def good (l : List I) (R k : ℕ) (x : States m I) :=
  track x ∈ pack plus (words R l) k

def window (b : ℕ) (s : Fin (m+1)) : Finset (Fin (m+1)) :=
  univ.image (fun d : Fin b => s + (d.val : Fin (m+1)))
def band (b : ℕ) (s : Fin (m+1)) (A : Finset I) : Finset (Slab (m+1) I) :=
  window b s ×ˢ A
def cost (u : List I) (b : ℕ) (s : Fin (m+1)) (x : States m I) :=
  ∑ d : Fin b, hit u (slice x (s + (d.val : Fin (m+1))))

theorem hit_nn (u : List I) (x : Config I) : 0≤hit u x := by
  unfold hit; split <;> norm_num

theorem bill_sum (g : Config I → ℝ) (x : States m I) :
    bill g (track x) = ∑ j, g (slice x j) := by
  have f (w : List (Config I)) : bill g w = (w.map g).sum := by
    induction w <;> simp_all [bill]
  rw [f,track,List.map_ofFn,List.sum_ofFn]
  rfl

theorem count (u : List I) (b : ℕ) (x : States m I) :
    ∑ s, cost u b s x = (b:ℝ)*bill (hit u) (track x) := by
  have e (d : Fin b) :
      (∑ s, hit u (slice x (s + (d.val : Fin (m+1))))) = ∑ s, hit u (slice x s) :=
    Equiv.sum_comp (Equiv.addRight (d.val : Fin (m+1))) (fun s => hit u (slice x s))
  unfold cost
  rw [sum_comm,bill_sum]
  simp only [e,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem prefix_rank {u w : List I} {x : Config I} (h : active u x=false) :
    rank (u++w) x ≤ u.length := by
  by_contra bad
  have k := (pin_prefix (l:=u++w) (x:=x) (a:=u.length) (by simp)).mpr (lt_of_not_ge bad)
  have z : active u x=true := by simpa [active] using k
  rw [z] at h
  contradiction

theorem prefix_member {u w : List I} {x : Config I} (h : active u x=false)
    (i : I) (hi : i ∈ (u++w).take (rank (u++w) x)) : i ∈ u := by
  have k := prefix_rank (w:=w) h
  rw [List.take_append_of_le_length k] at hi
  exact List.mem_of_mem_take hi

theorem fixed_prefix {A : Finset I} {u : List I} (skip : ∀ i ∈ A, i ∉ u)
    (b : ℕ) (s : Fin (m+1)) (x : States m I) (z : Config (band b s A)) (j : Fin (m+1)) :
    active u (slice (fill _ x z) j)=active u (slice x j) := by
  have e (i : I) (hi : i ∈ u) : slice (fill _ x z) j i = slice x j i := by
    have h : (j,i) ∉ band b s A := fun a => skip _ (mem_product.mp a).2 hi
    simp [slice,fill,h]
  apply Bool.eq_iff_iff.mpr
  simp only [active,passed_iff]
  exact and_congr_right (fun _ => forall_congr' (fun i => forall_congr' (fun hi => by rw [e i hi])))

def clear (u : List I) (b : ℕ) (s : Fin (m+1)) (x : States m I) :=
   ∀ j ∈ window b s, active u (slice x j)=false

theorem clear_same {A : Finset I} {u : List I} (skip : ∀ i ∈ A, i ∉ u)
    (b : ℕ) (s : Fin (m+1)) (x : States m I) (z : Config (band b s A)) :
    clear u b s (fill _ x z) ↔ clear u b s x := by
  simp only [clear,fixed_prefix skip]

theorem ranks_same {A : Finset I} {u : List I} (skip : ∀ i ∈ A, i ∉ u)
    (w : List I) (b : ℕ) (s : Fin (m+1)) (x : States m I) (z : Config (band b s A))
    (ok : clear u b s x) :
    (track x).map (rank (u++w)) = (track (fill _ x z)).map (rank (u++w)) := by
  rw [track,track,List.map_ofFn,List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  apply prefix_fixed
  intro i hi
  have ne : (j,i) ∉ band b s A := by
    intro h
    obtain ⟨a,c⟩ := mem_product.mp h
    exact skip _ c (prefix_member (ok j a) i hi)
  simp [slice,fill,ne]

theorem charged {u : List I} {b : ℕ} {s : Fin (m+1)} {x : States m I}
    (bad : ¬clear u b s x) : 1≤cost u b s x := by
  unfold clear at bad
  push_neg at bad
  obtain ⟨j,hj,h⟩ := bad
  obtain ⟨d,_,rfl⟩ := mem_image.mp hj
  have g := single_le_sum (s:=univ) (f:=fun i : Fin b =>
    hit u (slice x (s+(i.val : Fin (m+1))))) (fun _ _ => hit_nn _ _) (mem_univ d)
  have t : active u (slice x (s+(d.val : Fin (m+1))))=true := by
    cases e : active u (slice x (s+(d.val : Fin (m+1)))) <;> simp_all only
  have e : hit u (slice x (s+(d.val : Fin (m+1)))) = 1 := by rw [hit,if_pos t]
  exact le_trans e.symm.le g

#print axioms count
#print axioms ranks_same
#print axioms charged
end Bridge152
