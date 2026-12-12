import Words151
open scoped Matrix BigOperators
open Finset Tile148 Mirror150 Return150 Words151
noncomputable section
namespace Bridge154
variable {U : Type*} [Fintype U] [DecidableEq U]

abbrev Future (U : Type*) := U → List U → ℝ
abbrev Step (U : Type*) := U → U → List U → ℝ

def cost (K : Step U) (j : U) (q : List U) : U → List U → ℝ
  | i, [] => K i j q
  | i, x::a => K i x (a++j::q) * cost K j q x a

def chargePath (K : Step U) (v : Future U) (j : U) (q : List U) (i : U) (a : List U) :=
  cost K j q i a * v i (a++j::q)

def back (K : Step U) (A : Lang U) (v : Future U) : Future U :=
  fun j q => ∑ i, ∑ a ∈ A i j, chargePath K v j q i a

def part (p : U → Bool) (v : Future U) : Future U :=
  fun i q => if p i then v i q else 0

variable {A : Lang U} {s : U → Bool} {d : ℕ}

theorem cost_join (K : Step U) (i x j : U) (a b q : List U) :
    cost K j q i (a ++ x::b) = cost K x (b++j::q) i a * cost K j q x b := by
  induction a generalizing i with
  | nil => rfl
  | cons y a ih =>
    rw [List.cons_append,cost,cost,ih,List.append_assoc,List.cons_append,mul_assoc]

theorem charge_via (ok : valid A s d) (K : Step U) (v : Future U) (B : Lang U)
    (i x j : U) (q : List U) :
    ∑ a ∈ via (A i x) (B x j) x, chargePath K v j q i a =
      ∑ b ∈ B x j, cost K j q x b * ∑ a ∈ A i x, chargePath K v x (b++j::q) i a := by
  rw [via,sum_image]
  · rw [sum_product,sum_comm]
    apply sum_congr rfl
    intro b _
    rw [mul_sum]
    apply sum_congr rfl
    intro a _
    simp only [chargePath,cost_join,List.append_assoc,List.cons_append]
    ring
  · intro u hu w hw eq
    obtain ⟨_,sx,sa,_⟩ := ok _ _ _ (mem_product.mp hu).1
    obtain ⟨_,sy,sb,_⟩ := ok _ _ _ (mem_product.mp hw).1
    obtain ⟨h,_,k⟩ := split_first sa sb sx sy eq
    exact Prod.ext h k

theorem seek_row (ok : valid A s d) (K : Step U) (v : Future U)
    (p : U → Bool) (n : ℕ) (i j : U) (q : List U) :
    ∑ a ∈ seek A p (n+1) i j, chargePath K v j q i a =
      (if p j then ∑ a ∈ A i j, chargePath K v j q i a else 0) +
      ∑ x ∈ misses p, ∑ b ∈ seek A p n x j, cost K j q x b *
        ∑ a ∈ A i x, chargePath K v x (b++j::q) i a := by
  rw [seek,sum_union (direct_disjoint ok _ _ _ _),sum_biUnion (cross ok _ _ _ _)]
  simp only [charge_via ok]
  cases p j <;> simp

theorem seek_back (ok : valid A s d) (K : Step U) (v : Future U) (p : U → Bool) (n : ℕ) :
    back K (seek A p (n+1)) v =
      part p (back K A v) + back K (seek A p n) (part (off p) (back K A v)) := by
  funext j q
  rw [back]
  simp only [seek_row ok,sum_add_distrib,Pi.add_apply]
  congr 1
  · cases h : p j <;> simp [part,h,back]
  · rw [sum_comm,misses,sum_filter]
    apply sum_congr rfl
    intro x _
    cases h : p x with
    | true => simp [h,part,off,chargePath]
    | false =>
      rw [if_pos rfl,sum_comm]
      apply sum_congr rfl
      intro b _
      simp only [chargePath,part,off,h,back,←mul_sum]
      rfl

theorem narrow_back (K : Step U) (v : Future U) (p : U → Bool) (n : ℕ) :
    back K (narrow A p n) v = back K (seek A p n) (part p v) := by
  funext j q
  apply sum_congr rfl
  intro i _
  cases h : p i <;> simp [narrow,chargePath,part,h]

#print axioms cost_join
#print axioms seek_back
#print axioms narrow_back
end Bridge154
