import Fold161Iter
open Finset Tile148 Classical Fold160
open scoped BigOperators
noncomputable section
namespace Fold161
variable {n : ℕ}

def closed (W : Finset (Key n)) := W.powerset.filter (even read)
def fixed (W : Finset (Key n)) := univ.filter (fun x => ∀ e ∈ W,read e x=1)

theorem selector (W : Finset (Key n)) (x : Config (Node n)) :
    (∑ S ∈ W.powerset,mono read S x) =
      if (∀ e ∈ W,read e x=1) then (2:ℝ)^W.card else 0 := by
  have w : (∏ e ∈ W,(read e x + 1)) = ∑ S ∈ W.powerset,mono read S x := by
    rw [prod_add]
    simp [mono]
  rw [←w]
  split
  · rename_i h
    rw [prod_congr rfl (g:=fun _ => (2:ℝ)) (fun e he => by rw [h e he];norm_num),prod_const]
  · rename_i h
    push_neg at h
    obtain ⟨e,he,h⟩ := h
    exact prod_eq_zero he (by rw [(sq_eq_one_iff.mp (read_sq e x)).resolve_left h];norm_num)

theorem count (W : Finset (Key n)) :
    (closed W).card * (2:ℝ)^Fintype.card (Node n) =
      (fixed W).card * (2:ℝ)^W.card := by
  have h := sum_comm (s:=W.powerset) (t:=univ) (f:=fun S x => mono read S x)
  simp only [orthogonal read read_lin,selector] at h
  simpa only [←sum_filter,sum_const,nsmul_eq_mul,closed,fixed] using h

def pure (W : Finset (Key n)) := W ⊆ allowed n
def connected (W : Finset (Key n)) :=
  ∀ x : Config (Node n), (∀ v i,(v,some i)∈W → x v=x (toggle i v)) → ∀ v u,x v=x u

theorem agrees (x y : Bool) : spin x * spin y=1 ↔ x=y := by
  cases x <;> cases y <;> norm_num [spin]

theorem components (W : Finset (Key n)) (a : pure W) (b : connected W) :
    (fixed W).card=2 := by
  let f : Bool → Config (Node n) := fun x _ => x
  let o : Node n := fun _ => false
  have inj : Function.Injective f := fun _ _ h => congrFun h o
  have h : fixed W=univ.image f := by
    ext x
    rw [fixed,mem_filter,mem_image]
    constructor
    · rintro ⟨_,g⟩
      have s := b x (fun v i z => (agrees _ _).mp (g (v,some i) z))
      exact ⟨x o,mem_univ _,funext (s o)⟩
    · rintro ⟨y,_,rfl⟩
      refine ⟨mem_univ _,?_⟩
      rintro ⟨v,_|i⟩ e
      · exact ((mem_filter.mp (a e)).2 rfl).elim
      · exact (agrees y y).mpr rfl
  rw [h,card_image_of_injective _ inj,card_univ,Fintype.card_bool]

theorem cycle_count (W : Finset (Key n)) (a : pure W) (b : connected W) :
    (closed W).card * (2:ℕ)^Fintype.card (Node n) = 2 * 2^W.card := by
  have eq := count W
  rw [components W a b] at eq
  exact_mod_cast eq

#print axioms count
#print axioms components
#print axioms cycle_count
end Fold161
