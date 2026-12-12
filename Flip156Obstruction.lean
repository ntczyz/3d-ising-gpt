import Flip156Spectrum
import Flip156Strict
open Finset Tile148 Mirror150 Bridge155 Flip155 Corner156
open scoped Matrix BigOperators
noncomputable section
namespace Flip156
variable {X I J : Type*} [Fintype X] [DecidableEq X] [Fintype J] [Fintype I] [DecidableEq I]
local notation "U" => Config I

def Reciprocal (A : Sq X) :=
  ∃ (P : Sq X) (v : X → ℝ) (τ : Equiv.Perm X) (r : ℝ),
    Modes A P v ∧ 0≤r ∧ ∀ x,v x*v (τ x)=r

def Independent (A : Sq X) (J : Type*) [Fintype J] :=
  ∃ (P : Sq X) (ε : X ≃ Config J) (a : ℝ) (q : J → ℝ),
    (∀ j,0≤q j) ∧ Modes A P (fun x => a*∏ j,if ε x j then q j else 1)

theorem independent_reciprocal {A : Sq X} (m : Independent A J) : Reciprocal A := by
  obtain ⟨P,ε,a,q,hq,h⟩ := m
  let inv : Equiv.Perm (Config J) :=
    Equiv.ofBijective _ (show Function.Involutive (Flip155.opp (I:=J)) from Flip155.opp_opp).bijective
  let τ := (ε.trans inv).trans ε.symm
  refine ⟨P,_,τ,a^2*(∏ j,q j),h,mul_nonneg (sq_nonneg a) (prod_nonneg (fun j _ => hq j)),?_⟩
  intro x
  have p : ε (τ x)=Flip155.opp (ε x) := ε.apply_symm_apply _
  rw [p,mul_mul_mul_comm,←sq,←prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro j _
  cases b : ε x j <;> simp [Flip155.opp,b]

theorem sign_square (I : Type*) [Fintype I] [DecidableEq I] (n : ℕ) :
    let S : Sq (Line (Config I) n) := Matrix.diagonal Flip155.sign
    S*S=1 := by
  dsimp only
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  rw [Matrix.diagonal_apply,Matrix.one_apply,sign_unit]

theorem reciprocal_trace {t : ℝ} (ht : 0<t) (lt : t<1) (F : Finset (I × I))
    (b : U) (hb : ∀ e∈F,b e.1≠b e.2) (c : U) (n : ℕ)
    (h : Reciprocal (dressed t F c n)) :
    Matrix.trace (dressed t F (Tile148.flip b c) n)=Matrix.trace (dressed t F c n) := by
  obtain ⟨P,v,τ,r,m,hr,p⟩ := h
  have eq := m.same_trace (positive ht lt F n) (det_square t F b hb c n) (sign_square I n)
    (cross t F b hb c n) τ r hr p
  rw [Matrix.trace_transpose] at eq
  refine Eq.trans ?_ eq
  let e := Equiv.ofBijective _ (alt_sq (n:=n) (Flip155.opp b)).bijective
  exact (Equiv.sum_comp e (fun x => dressed t F (Tile148.flip b c) n x x)).symm

theorem no_reciprocal {t : ℝ} (ht : 0<t) (lt : t<1) (F : Finset (I × I))
    (ne : F.Nonempty) (b : U) (hb : ∀ e∈F,b e.1≠b e.2) (n : ℕ) :
    ¬ Reciprocal (dressed t F plus (n+1)) := by
  intro h
  obtain ⟨e,he⟩ := ne
  have eq : Tile148.flip b (plus (I:=I))=b := by
    funext i
    cases f : b i <;> simp [Tile148.flip,plus,f]
  have p := reciprocal_trace ht lt F b hb plus (n+1) h
  rw [eq] at p
  have q := trace_strict ht lt F b e he (hb e he) n 0
  rw [pow_one,pow_one] at q
  exact q.ne p

theorem no_independent {t : ℝ} (ht : 0<t) (lt : t<1) (F : Finset (I × I))
    (ne : F.Nonempty) (b : U) (hb : ∀ e∈F,b e.1≠b e.2) (n : ℕ) :
    ¬ Independent (dressed t F plus (n+1)) J :=
  fun h => no_reciprocal ht lt F ne b hb n (independent_reciprocal h)

#print axioms independent_reciprocal
#print axioms reciprocal_trace
#print axioms no_reciprocal
#print axioms no_independent
end Flip156
