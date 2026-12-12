import Tile148
/-! Contract selected double edges in a reflection network.
Edges and fields keep their labels even when their images coincide. -/
open Finset Tile148
open scoped BigOperators Classical
noncomputable section
namespace Words160
variable {I J L B : Type*}

def agrees (E : L → I × I) (S : Finset L) (A : Config I) :=
  ∀ e ∈ S,A (E e).1=A (E e).2

def pinned (P : Finset I) (A : Config I) := ∀ i ∈ P,A i=false

structure Contracts (q : I → J) (E : L → I × I) (S : Finset L) : Prop where
  onto : Function.Surjective q
  link : ∀ e ∈ S,q (E e).1=q (E e).2
  fiber : ∀ A,agrees E S A → ∀ i j,q i=q j → A i=A j

def edges (q : I → J) (E : L → I × I) :=
  fun e => (q (E e).1,q (E e).2)

def bare (t : ℝ) (E : L → I × I) (T : Finset L) (A : Config I) :=
  ∏ e∈T, (1+t^2*spin (A (E e).1)*spin (A (E e).2))

def field (t : ℝ) (φ : B → I) (H : Finset B) (A : Config I) :=
  ∏ b∈H, (1+t*spin (A (φ b)))

def active (t : ℝ) (E : L → I × I) (S : Finset L) (A : Config I) :=
  ∏ e∈S, t*(1+spin (A (E e).1)*spin (A (E e).2))

theorem atom (t : ℝ) (x y : Bool) :
    t*(1+spin x*spin y)=if x=y then 2*t else 0 := by
  cases x <;> cases y <;> norm_num [spin] <;> ring

theorem active_eq (t : ℝ) (E : L → I × I) (S : Finset L) (A : Config I) :
    active t E S A=if agrees E S A then (2*t)^S.card else 0 := by
  by_cases a : agrees E S A
  · rw [if_pos a,active,←prod_const]
    exact prod_congr rfl (fun e he => by rw [atom,if_pos (a e he)])
  · rw [if_neg a,active]
    unfold agrees at a
    push_neg at a
    obtain ⟨e,he,d⟩ := a
    exact prod_eq_zero he (by rw [atom,if_neg d])

variable {q : I → J} {E : L → I × I} {S : Finset L}

theorem pull_agrees (c : Contracts q E S) (v : Config J) : agrees E S (v ∘ q) :=
  fun e he => congrArg v (c.link e he)

theorem pull_inj (c : Contracts q E S) {v w : Config J}
    (e : v ∘ q=w ∘ q) : v=w := by
  funext j
  obtain ⟨i,rfl⟩ := c.onto j
  exact congrFun e i

theorem descend (c : Contracts q E S) (A : Config I) (a : agrees E S A) :
    ∃ v : Config J,v ∘ q=A := by
  choose r hr using c.onto
  exact ⟨A ∘ r,funext (fun i => c.fiber A a (r (q i)) i (hr _))⟩

theorem pull_pin [DecidableEq J] (q : I → J) (P : Finset I) (v : Config J) :
    pinned P (v ∘ q) ↔ pinned (P.image q) v := by
  constructor
  · intro h j p
    obtain ⟨i,hi,rfl⟩ := mem_image.mp p
    exact h i hi
  · intro h i hi
    exact h _ (mem_image_of_mem _ hi)

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem push (c : Contracts q E S) (P : Finset I) (g : Config I → ℝ) :
    (∑ A : Config I,if pinned P A ∧ agrees E S A then g A else 0) =
      ∑ v : Config J,if pinned (P.image q) v then g (v ∘ q) else 0 := by
  rw [←sum_filter,←sum_filter]
  symm
  apply sum_bij (fun v _ => v ∘ q)
  · intro v hv
    exact mem_filter.mpr ⟨mem_univ _,(pull_pin q P v).mpr (mem_filter.mp hv).2,
      pull_agrees c v⟩
  · intro v _ w _ h
    exact pull_inj c h
  · intro A h
    obtain ⟨p,a⟩ := (mem_filter.mp h).2
    obtain ⟨v,rfl⟩ := descend c A a
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,(pull_pin q P v).mp p⟩,rfl⟩
  · intro v _
    rfl

def partition (t : ℝ) (E : L → I × I) (T : Finset L) (φ : B → I) (H : Finset B)
    (P : Finset I) :=
  ∑ A : Config I,if pinned P A then bare t E T A*field t φ H A else 0

theorem contract (c : Contracts q E S) (t : ℝ) (T : Finset L) (φ : B → I)
    (H : Finset B) (P : Finset I) :
    (∑ A : Config I,if pinned P A ∧ agrees E S A then
        bare t E T A*field t φ H A else 0) =
      partition t (edges q E) T (q ∘ φ) H (P.image q) :=
  push c P (fun A => bare t E T A*field t φ H A)

theorem double_contract (c : Contracts q E S) (t : ℝ) (T : Finset L) (φ : B → I)
    (H : Finset B) (P : Finset I) :
    (∑ A : Config I,if pinned P A then
        active t E S A*bare t E T A*field t φ H A else 0) =
      (2*t)^S.card*partition t (edges q E) T (q ∘ φ) H (P.image q) := by
  rw [←contract c,mul_sum]
  apply sum_congr rfl
  intro A _
  rw [active_eq]
  by_cases a : agrees E S A <;> by_cases p : pinned P A <;> simp [a,p,mul_assoc]

#print axioms active_eq
#print axioms descend
#print axioms push
#print axioms contract
#print axioms double_contract
end Words160
