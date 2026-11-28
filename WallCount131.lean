import ExactRadius131
import Mathlib.Algebra.BigOperators.Ring

namespace WallCount131
open scoped BigOperators
open WallGas130 RectGas130 PowerSeries IntegerWall130
variable {B : Type} [DecidableEq B]

/-- Enumerate only walls of the indicated cardinality, testing every face. -/
def walls (G : Grid B) (u : Finset B) (j : ℕ) :=
  (u.powersetCard j).filter (fun d => ∀ f∈G.faces,(f∩d).card%2=0)

def q (G : Grid B) (u : Finset B) (j : ℕ) : ℤ := (walls G u j).card

theorem q_coeff (G : Grid B) (u : Finset B) (j : ℕ) :
    coeff ℤ j (G.Z weight u)=q G u j := by
  classical
  let T := (Finset.univ : Finset (G.Config u)).filter (fun d => j=d.val.card)
  have sets : T.image Subtype.val=walls G u j := by
    ext d
    simp only [T,walls,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨e,h,rfl⟩
      exact ⟨⟨e.property.1,h.symm⟩,fun f hf => Nat.even_iff.mp (e.property.2 f hf)⟩
    · rintro ⟨⟨sub,size⟩,ok⟩
      exact ⟨⟨d,sub,fun f hf => Nat.even_iff.mpr (ok f hf)⟩,size.symm,rfl⟩
  have counts : T.card=(walls G u j).card := by
    rw [←sets,Finset.card_image_of_injective _ Subtype.val_injective]
  simpa only [Grid.Z,weight,Finset.prod_const,map_sum,coeff_X_pow,Finset.sum_boole,q] using
    (show (∑ d : G.Config u, if j=d.val.card then (1:ℤ) else 0)=q G u j by
      rw [Finset.sum_boole]; exact congrArg Int.ofNat counts)

def jet (G : Grid B) (u : Finset B) (a : B) (n : ℕ) : ℤ :=
  2*(q G u n-q G (u.erase a) n) - ∑ j : Fin n,q G u (n-j.val)*jet G u a j.val
termination_by n

theorem exact_jet (G : Grid B) (u : Finset B) (a : B) (n : ℕ) :
    coeff ℤ n (defect G u a)=jet G u a n := by
  let Q:=G.Z weight u
  let T:=G.Z weight (u.erase a)
  have idn : defect G u a*Q=Q+Q-(T+T) := by
    calc
      _ = Q+Q-(T+T)*(Q*inverse G u) := by dsimp only [defect,half,Q,T]; ring
      _ = _ := by rw [show Q*inverse G u=1 from inv_identity G u,mul_one]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have e:=congrArg (coeff ℤ n) idn
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk _ n,Finset.sum_range_succ,
      Nat.sub_self,coeff_zero_eq_constantCoeff_apply,show constantCoeff ℤ Q=1 from constant_one G u,
      mul_one,map_sub,map_add,map_add] at e
    rw [jet]
    change _ = 2*(q G u n-q G (u.erase a) n)-_
    simp only [Q,T,q_coeff] at e
    rw [←Fin.sum_univ_eq_sum_range] at e
    have sumEq : (∑ j : Fin n,coeff ℤ j.val (defect G u a)*q G u (n-j.val))=
        ∑ j : Fin n,q G u (n-j.val)*jet G u a j.val :=
      Finset.sum_congr rfl (fun j _ => by rw [ih j.val j.isLt,mul_comm])
    rw [sumEq] at e
    omega

/-- The free box of the explicit localization theorem uses a physical x bond at its center. -/
def coefficient (n : ℕ) : ℤ :=
  let l:=n+1
  let X:=2*l+1
  let Y:=2*l
  jet (grid X Y Y) (sites X Y Y) (.x l l l) n

theorem true_coefficient (n : ℕ) : CubicBranch130.coeff n=coefficient n :=
  (ExactRadius131.exact_row n (n+1) le_rfl).trans (exact_jet _ _ _ _)

theorem true_correlation (K : ℝ) (small : Real.exp (-2*K)<JetDisk130.radius) :
    FreeState105.correlation K 1 =
      1-∑' n : ℕ,(coefficient n:ℝ)*Real.exp (-2*K)^n := by
  rw [CubicBranch130.cubic_ising K small]
  simp only [true_coefficient]
end WallCount131
