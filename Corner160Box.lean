import Corner160Pad
open Finset Tile148 Classical Bridge160 Real
open scoped BigOperators
noncomputable section
namespace Fold160
variable {a b c p q r : ℕ}

abbrev Bond (a b c : ℕ) := {e : Box a b c × Box a b c // forward e.1 e.2}

def edgeBit (ha : a≤2^p) (hb : b≤2^q) (hc : c≤2^r) (e : Bond a b c) :=
  (step_bit ha hb hc e.1.1 e.1.2 e.2).choose

theorem bit_spec (ha : a≤2^p) (hb : b≤2^q) (hc : c≤2^r) (e : Bond a b c) :
    toggle (edgeBit ha hb hc e) (point p q r e.1.1) = point p q r e.1.2 :=
  (step_bit ha hb hc e.1.1 e.1.2 e.2).choose_spec

def slot (ha : a≤2^p) (hb : b≤2^q) (hc : c≤2^r) (e : Bond a b c) : Key (p+(q+r)) :=
  (point p q r e.1.1,some (edgeBit ha hb hc e))

theorem slot_inj (ha : a≤2^p) (hb : b≤2^q) (hc : c≤2^r) :
    Function.Injective (slot ha hb hc) := by
  intro e d h
  have x : point p q r e.1.1 = point p q r d.1.1 := congrArg Prod.fst h
  have i : edgeBit ha hb hc e = edgeBit ha hb hc d := Option.some.inj (congrArg Prod.snd h)
  refine Subtype.ext (Prod.ext (point_inj ha hb hc x) (point_inj ha hb hc ?_))
  rw [←bit_spec ha hb hc e,←bit_spec ha hb hc d,x,i]

def init (ha : a≤2^p) (hb : b≤2^q) (hc : c≤2^r) (K : ℝ) : ArrayC (p+(q+r)) :=
  fun j => if j ∈ univ.image (slot ha hb hc) then (cosh K,sinh K) else (1,0)

def physical (K : ℝ) (x : Config (Box a b c)) :=
  ∏ e : Bond a b c, exp (K*(spin (x e.1.1)*spin (x e.1.2)))

theorem IsingWeight (K : ℝ) (u v : Bool) :
    val (cosh K,sinh K) (spin u * spin v) = exp (K*(spin u*spin v)) := by
  cases u <;> cases v <;> norm_num [spin,val,cosh_eq,sinh_eq] <;> ring

theorem mask (ha : a≤2^p) (hb : b≤2^q) (hc : c≤2^r) (K : ℝ)
    (y : Config (Node (p+(q+r)))) :
    factor read (init ha hb hc K) y = physical K (y ∘ point p q r : Config (Box a b c)) := by
  rw [factor,←prod_subset (subset_univ (univ.image (slot ha hb hc))) (by
    intro j _ h; simp [init,h,val]),prod_image (fun _ _ _ _ h => slot_inj ha hb hc h),physical]
  apply prod_congr rfl
  intro e he
  rw [init,if_pos (mem_image_of_mem (slot ha hb hc) he)]
  simp only [slot,read,bit_spec,Function.comp_apply,IsingWeight]

def boxZ (a b c : ℕ) (K : ℝ) := ∑ x : Config (Box a b c),physical K x

theorem all_boxes (ha : a≤2^p) (hb : b≤2^q) (hc : c≤2^r) (K : ℝ) :
    solve (p+(q+r)) (init ha hb hc K) =
      (2:ℝ)^(2^(p+(q+r))-a*(b*c)) * boxZ a b c K := by
  rw [exact_all,Z]
  simp only [mask]
  rw [pad (point_inj ha hb hc) (physical K)]
  simp only [boxZ,Node,Box,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_prod]


#print axioms slot_inj
#print axioms IsingWeight
#print axioms mask
#print axioms all_boxes
end Fold160
