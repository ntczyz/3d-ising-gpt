import Fold164Gray
open Fold160 Finset Classical
noncomputable section
namespace Fold164.Gray
variable {n : ℕ}

def pin (s : Finset (Fin n)) (z x : Node n) := ∀ j ∈ s,x j = z j
def size (P : Node n → Prop) := (univ.filter P).card

theorem twice (s : Finset (Fin n)) (z : Node n) (i : Fin n) (h : i ∉ s) :
    size (pin s z) = 2 * size (pin (insert i s) z) := by
  let u := univ.filter (pin s z)
  let p (x : Node n) := x i = z i
  have q : u.filter p = univ.filter (pin (insert i s) z) := by
    ext x
    simp [u,p,pin,and_comm]
  have r (x : Node n) : toggle i x ∈ u ↔ x ∈ u := by
    simp only [u,mem_filter,mem_univ,true_and,pin]
    have ne (j) (hj : j ∈ s) : j ≠ i := by rintro rfl; contradiction
    constructor
    · exact fun f j hj => by simpa [toggle,ne j hj] using f j hj
    · exact fun f j hj => by simpa [toggle,ne j hj] using f j hj
  have invol (x : Node n) : toggle i (toggle i x) = x := by
    funext j
    by_cases e : j=i <;> simp [toggle,e]
  have v : (u.filter p).card = (u.filter (fun x => ¬p x)).card := by
    apply card_bij (fun x _ => toggle i x)
    · intro x hx
      obtain ⟨a,b⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(r x).mpr a,by change x i = z i at b; simp [p,toggle,b]⟩
    · intro x _ y _ e
      have z' := congrArg (toggle i) e
      simpa [invol] using z'
    · intro x hx
      obtain ⟨a,b⟩ := mem_filter.mp hx
      refine ⟨toggle i x,mem_filter.mpr ⟨(r x).mpr a,?_⟩,?_⟩
      · change x i ≠ z i at b
        change toggle i x i = z i
        cases e : x i <;> cases f : z i <;> simp [toggle,e,f] at b ⊢
      · funext j
        by_cases e : j=i <;> simp [toggle,e]
  change u.card = 2 * (univ.filter (pin (insert i s) z)).card
  rw [←q,two_mul,←filter_card_add_filter_neg_card_eq_card (s:=u) (p:=p),←v]

theorem density (s : Finset (Fin n)) (z : Node n) :
    2^s.card * size (pin s z) = 2^n := by
  induction s using Finset.induction_on with
  | empty => have r : pin ∅ z = fun _ => True := by funext x; simp [pin]
             simp [r,size,Node,Fintype.card_fun]
  | @insert i s h ih =>
    rw [card_insert_of_not_mem h,pow_succ,mul_assoc,←twice s z i h,ih]
#print axioms density
end Fold164.Gray
