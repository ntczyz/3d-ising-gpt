import Gate167Word
import Hyper167Grid
open Gate165 Grid165 Grid166 Vacuum166 Hyper167 Finset Classical
open scoped BigOperators
noncomputable section
namespace Grid167
def entry (K : ℝ) (l r : Tag) :=
  if l.1 then 0 else weight K r.1 l.2 r.2

theorem tag_weight (K : ℝ) (x : State Port) (r : Tag) :
    raw K x r=entry K (tag x) r := by
  have a : chi x all=spin (tag x).1 := (chi_sym _ _).trans (character x .whole)
  cases h : (tag x).1
  · have q : ok x (tag x).2 :=
      ⟨by rw [a,h]; rfl,(chi_sym _ _).trans (character x .east),
        (chi_sym _ _).trans (character x .north),(chi_sym _ _).trans (character x .up)⟩
    rw [raw_of_ok K q,entry,h]
    rfl
  · have p : chi x all ≠ 1 := by rw [a,h]; norm_num [spin]
    rw [raw,dif_neg p,entry,h]
    rfl

variable {B V : Type} [Fintype B] [Fintype V] [DecidableEq V]

def phase (L : Layout B V) (l r : B → Tag) :=
  channel mask L r (sectionWord L l)

def value (K : ℝ) (L : Layout B V) (l r : B → Tag) :=
  (∏ b,entry K (l b) (r b)) * Grid167.phase L l r

def bothWords (K : ℝ) (L : Layout B V) :=
  (∑ l ∈ words L,∑ r ∈ words L,value K L l r) * ((kernel (record L)).card:ℝ)

theorem row (K : ℝ) (g : Film B V) {l : Bool × B → Tag} (h : l ∈ words (place g)) :
    kept (place g) mask (thermal (place g) K (sectionWord (place g) l))
      (sectionWord (place g) l) = ∑ r ∈ words (place g),value K (place g) l r := by
  have w (b : Bool × B) (r : Tag) :
      thermal (place g) K (sectionWord (place g) l) b r=entry K (l b) r := by
    rw [thermal,tag_weight]
    exact congrArg (fun j => entry K j r) (congrFun (right_inverse _ h) b)
  simp only [kept,allowed,w,←sum_filter,filter_mem_eq_inter,univ_inter,value,Grid167.phase]

theorem reassembled (K : ℝ) (g : Film B V) :
    closed (place g) K=bothWords K (place g) := by
  rw [closed,reindex,sum_image (fun _ _ _ _ h => sig_inj h),bothWords]
  exact congrArg (fun x => x * ((kernel (record (place g))).card : ℝ))
    (sum_congr rfl (fun _ h => row K g h))

variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
  [DecidableEq I] [DecidableEq J] [DecidableEq H]

theorem ising (e : Motion I J H) (K : ℝ) (m : Block I J H → Axis) :
    Z e K = bothWords K (layout e m) := by
  rw [Hyper167.original e K m]
  exact reassembled K (frame e m)

#print axioms tag_weight
#print axioms row
#print axioms reassembled
#print axioms ising
end Grid167
