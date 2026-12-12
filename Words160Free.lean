import Words160Components
open Finset Tile148
open scoped BigOperators Classical
noncomputable section
namespace Words160
variable {I J L B : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {q : I → J} {E : L → I × I} {S : Finset L}

def fill (P : Finset I) (v : Config {i : I // i ∉ P}) : Config I :=
  fun i => if h : i∈P then false else v ⟨i,h⟩

theorem sum_free (P : Finset I) (g : Config I → ℝ) :
    (∑ A : Config I,if pinned P A then g A else 0)=
      ∑ v : Config {i : I // i ∉ P},g (fill P v) := by
  rw [←sum_filter]
  symm
  apply sum_bij (fun v _ => fill P v)
  · intro v _
    refine mem_filter.mpr ⟨mem_univ _,fun i hi => ?_⟩
    simp [fill,hi]
  · intro v _ w _ h
    funext i
    simpa [fill,i.property] using congrFun h i.val
  · intro A h
    refine ⟨fun i => A i.val,mem_univ _,?_⟩
    funext i
    rw [fill]
    split
    · exact ((mem_filter.mp h).2 i (by assumption)).symm
    · rfl
  · intro v _
    rfl

theorem free_size (P : Finset I) :
    Fintype.card {i : I // i ∉ P} = Fintype.card I-P.card := by
  rw [Fintype.card_subtype_compl (fun i => i∈P)]
  simp

theorem exact_count (c : Contracts q E S) (P : Finset I) :
    (∑ A : Config I,if pinned P A ∧ agrees E S A then (1:ℝ) else 0) =
      2^(Fintype.card J-(P.image q).card) := by
  rw [push c P (fun _ => 1),sum_free (P.image q) (fun _ => 1)]
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,Config,Fintype.card_fun,
    Fintype.card_bool,free_size,Nat.cast_pow,Nat.cast_ofNat]

theorem loop_factor (t : ℝ) (E : L → I × I) (T : Finset L) (A : Config I) :
    bare t E T A =
      (1+t^2)^(T.filter (fun e => (E e).1=(E e).2)).card *
        bare t E (T.filter (fun e => (E e).1≠(E e).2)) A := by
  rw [bare,bare,←prod_filter_mul_prod_filter_not (s:=T) (p:=fun e => (E e).1=(E e).2),
    ←prod_const]
  congr 1
  apply prod_congr rfl
  intro e he
  rw [(mem_filter.mp he).2]
  cases A (E e).2 <;> simp [spin]

theorem pin_factor (t : ℝ) (φ : B → I) (H : Finset B) (P : Finset I)
    (A : Config I) (p : pinned P A) :
    field t φ H A =
      (1+t)^(H.filter (fun b => φ b∈P)).card *
        field t φ (H.filter (fun b => φ b∉P)) A := by
  rw [field,field,←prod_filter_mul_prod_filter_not (s:=H) (p:=fun b => φ b∈P),←prod_const]
  congr 1
  apply prod_congr rfl
  intro b hb
  rw [p _ (mem_filter.mp hb).2]
  simp [spin]

theorem clean (t : ℝ) (E : L → I × I) (T : Finset L) (φ : B → I) (H : Finset B)
    (P : Finset I) :
    partition t E T φ H P =
    (1+t^2)^(T.filter (fun e => (E e).1=(E e).2)).card *
    (1+t)^(H.filter (fun b => φ b∈P)).card *
      partition t E (T.filter (fun e => (E e).1≠(E e).2))
        φ (H.filter (fun b => φ b∉P)) P := by
  rw [partition,partition,mul_sum]
  apply sum_congr rfl
  intro A _
  by_cases a : pinned P A
  · rw [if_pos a,if_pos a,loop_factor,pin_factor _ _ _ P A a]
    ring
  · rw [if_neg a,if_neg a,mul_zero]

#print axioms sum_free
#print axioms exact_count
#print axioms loop_factor
#print axioms pin_factor
#print axioms clean
end Words160
