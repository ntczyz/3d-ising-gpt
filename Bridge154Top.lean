import Bridge154Tilt
import Accuracy153
open scoped Matrix BigOperators
open Finset Tile148 Mirror150 Return150 Words151 Fold151Rank Disjoint153 IsingPair150 Real
open Pauli149 (Mat plus T compatible)
open Bridge153 (order)
noncomputable section
namespace Bridge154
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
local notation "U" => Config I
local notation "W" => Config J
local notation "S" => Config (I ⊕ J)
variable {t q x y α s : ℝ} {h : Config J → ℝ}
variable {G : Finset (J × J)} {E : Finset (I × I)} {l : List I} {w : List J}
variable {f : Step (Config (I⊕J))}

theorem top_bound {R : ℕ} {K : Step (Config (I⊕J))} {B : Mat I}
    (p : 0≤K) (ph : ∀ i,0<h i) (all : ∀ i,i∈l)
    (m : Matches K atom h B) (norm : process R B l plus plus=1) (w : List J)
    (v : List S) :
    ∑ a ∈ words R (order l w), cost K plus v plus a ≤ 1 := by
  let V := lift (I:=I) h (fun _ => 1)
  have pv : 0≤V := fun i _ => mul_nonneg zero_le_one (ph _).le
  have u := matches_end m (fun i => (ph i).le) all norm
  have e := run_major (valid_run valid_atom R (l.map (Sum.inl : I → I⊕J))) p pv u R
    (w.map Sum.inr)
  rw [←run_append] at e
  have b : (∑ a ∈ words R (order l w), cost K plus v plus a * h plus) ≤ h plus := by
    have d := le_trans (single_le_sum (f:=fun i => ∑ a ∈ run R atom (order l w) i plus,
      chargePath K V plus v i a)
      (fun i _ => sum_nonneg (fun a _ => mul_nonneg (cost_nn p _ _ _ _) (pv _ _)))
      (mem_univ (plus (I:=I⊕J)))) (e plus v)
    simpa only [words,chargePath,V,lift,one_mul,show (plus (I:=I⊕J) ∘ Sum.inr)=plus from rfl] using d
  rw [←sum_mul] at b
  exact le_of_mul_le_mul_right (b.trans_eq (one_mul _).symm) (ph _)

def Centered (t q : ℝ) (G : Finset (J × J)) (h : W → ℝ) (f : Step S) :=
  ∀ (j : S) (v : List S) (b : U), ∑ a : W,
    T t q G (j ∘ Sum.inr) a * h a * f (Sum.elim b a) j v = 0

theorem physical_match (hq : 0<q) (eig : PositivePair t q G α h)
    (zero : Centered t q G h f) (x s : ℝ) (E : Finset (I × I)) :
    Matches (adapt (T t q (Bridge153.union E G)) (x/α) s f) atom h (x • T t q E) := by
  apply matches_start
  intro j v b
  let B := T t q E b (j ∘ Sum.inl)
  let u := j ∘ Sum.inr
  have e (a : W) : adapt (T t q (Bridge153.union E G)) (x/α) s f (Sum.elim b a) j v * h a =
      (x/α*B) * (T t q G u a * h a + s*(T t q G u a * h a * f (Sum.elim b a) j v)) := by
    rw [adapt,Bridge153.tensor t q hq,
      show (Sum.elim b a ∘ Sum.inl)=b from rfl,
      show (Sum.elim b a ∘ Sum.inr)=a from rfl,
      show T t q G a (j ∘ Sum.inr) = T t q G u a from
        congrArg (fun X : Mat J => X u a) (OrbitInsert149.T_symmetric t q G)]
    dsimp [B]
    ring
  have hz : (∑ a, T t q G u a * h a * f (Sum.elim b a) j v)=0 := zero j v b
  have he : (∑ a,T t q G u a*h a)=α*h u := eig.eigen u
  simp only [e,←mul_sum,sum_add_distrib,hz,he,mul_zero,add_zero,Matrix.smul_apply,smul_eq_mul]
  change x/α*B*(α*h u)= x*B*h u
  have a := eig.root
  field_simp
  ring

theorem physical_adaptive (ht : 0<t) (lt : t<1) (hq : 1≤q)
    (all : ∀ i,i∈l) {R : ℕ}
    (aux : IsRoot (T t q E) l R x)
    (root : IsRoot (T t q (Bridge153.union E G)) (order l w) R y)
    (eig : PositivePair t q G α h) (hf : ∀ i j v,|f i j v|≤1)
    (zero : Centered t q G h f) (small : |s|≤1/2) (v : List S) :
    let M := T t q (Bridge153.union E G)
    s*(single M y R (order l w) (tally f v plus) / single M y R (order l w) span) ≤
      log α-log (x/y)+2*s^2 := by
  let M := T t q (Bridge153.union E G)
  have zp := div_pos aux.1 eig.root
  have nn : Positive M := fun i j => (entry_pos _ _ ht lt hq _ i j).le
  have p : 0 ≤ adapt M (x/α) s f := fun i j g =>
    mul_nonneg (mul_nonneg zp.le (nn i j)) (tilt_pos small (hf i j g)).le
  have m := physical_match (zero_lt_one.trans_le hq) eig zero x s E
  have b := adaptive_mean zp nn small hf root v (top_bound p eig.positive all m aux.2 w v)
  rw [log_div aux.1.ne' eig.root.ne'] at b
  rw [log_div aux.1.ne' root.1.ne']
  exact b.trans_eq (by ring)

#print axioms top_bound
#print axioms physical_match
#print axioms physical_adaptive
end Bridge154
