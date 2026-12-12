import Corner156
open Finset Tile148 Mirror150 Bridge155 Corner155 Corner156 Flip155
open Pauli149 (plane pair)
open scoped BigOperators Matrix
noncomputable section
namespace Bridge157
variable {I : Type*} [Fintype I] [DecidableEq I] {n m : ℕ}
local notation "U" => Config I

def neg (u : Line U n) : Line U n := fun i => opp (u i)

theorem neg_neg (u : Line U n) : neg (neg u)=u := funext fun i => opp_opp (u i)

theorem neg_cons (x : U) (u : Line U n) :
    neg (Fin.cons x u) = Fin.cons (opp x) (neg u) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [neg]

theorem neg_zero (u : Line U (n+1)) : neg u 0=opp (u 0) := rfl

theorem neg_tail (u : Line U (n+1)) : Fin.tail (neg u)=neg (Fin.tail u) := rfl

theorem before_neg (x : U) (u : Line U n) (i : Fin n) :
    before (opp x) (neg u) i = opp (before x u i) := by
  unfold before
  split <;> rfl

theorem plane_neg (t : ℝ) (F : Finset (I×I)) (x : U) :
    plane t F (opp x)=plane t F x := by
  apply prod_congr rfl
  intro e _
  cases h : x e.1 <;> cases k : x e.2 <;> simp [pair,opp,spin,h,k]

theorem V_neg (t : ℝ) (x y : U) : V t (opp x) (opp y)=V t x y :=
  (vertical_same t (fun _ => true) x y).symm

theorem wire_neg (t : ℝ) (F : Finset (I×I)) (c : U) (u : Line U n) :
    wire (plane t F) (V t) (opp c) (neg u)=wire (plane t F) (V t) c u := by
  apply prod_congr rfl
  intro i _
  rw [before_neg,show neg u i=opp (u i) from rfl,plane_neg,V_neg]

theorem grid_neg (t : ℝ) (F : Finset (I×I))
    (u : Line U m) (v : Line U n) (p : Line (Line U m) n) :
    grid (plane t F) (V t) (neg u) (neg v) (fun i => neg (p i)) =
      grid (plane t F) (V t) u v p := by
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  intro j _
  have e : before (neg u) (fun i => neg (p i)) i j = opp (before u p i j) := by
    unfold before
    split <;> rfl
  rw [e,show neg v i=opp (v i) from rfl,before_neg,show (fun k => neg (p k)) i j=opp (p i j) from rfl,
    plane_neg,V_neg,V_neg]

theorem rect_neg (t : ℝ) (F : Finset (I×I)) (u : Line U m) (v : Line U n) :
    rect (plane t F) (V t) (neg u) (neg v)=rect (plane t F) (V t) u v := by
  have inv : Function.Involutive (fun p : Line (Line U m) n => fun i => neg (p i)) :=
    fun p => funext fun i => Bridge157.neg_neg (p i)
  exact (Fintype.sum_equiv (Equiv.ofBijective _ inv.bijective) _ _
    (fun p => (grid_neg t F u v p).symm)).symm

theorem square_neg (t : ℝ) (F : Finset (I×I)) (n : ℕ) (u v : Line U n) :
    square (plane t F) (V t) n (neg u) (neg v)=square (plane t F) (V t) n u v :=
  rect_neg t F u v

theorem dressed_neg (t : ℝ) (F : Finset (I×I)) (c : U) (n : ℕ) (u v : Line U n) :
    dressed t F (opp c) n (neg u) (neg v)=dressed t F c n u v := by
  rw [dressed,dressed,wire_neg,square_neg]

#print axioms wire_neg
#print axioms square_neg
#print axioms dressed_neg
end Bridge157
