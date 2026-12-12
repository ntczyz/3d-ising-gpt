import Corner157Recover
import Corner156Sum
open Finset Tile148 Mirror150 Bridge155 Corner155 Corner156 Flip155
open scoped Matrix BigOperators
noncomputable section
namespace Corner157
variable {I : Type*} [Fintype I] [DecidableEq I] {t : ℝ} {n : ℕ}
local notation "U" => Config I
local notation "L" => Line (Config I)

def evolve (t : ℝ) (F : Finset (I×I)) (C : Sq (L n)) : Sq (L (n+1)) :=
  kernel (V t) (n+1) * core (Pauli149.plane t F) (V t) C * (kernel (V t) (n+1))ᵀ

def dress (t : ℝ) (F : Finset (I×I)) (c : U) (C : Sq (L n)) :=
  Matrix.diagonal (weight t F c n) * C

def encode (t : ℝ) (F : Finset (I×I)) (b c : U) (C : Sq (L n)) :=
  dress t F c C + companion b (dress t F (Tile148.flip b c) C)

def advance (t : ℝ) (F : Finset (I×I)) (b c : U) (i : I) (Z : Sq (L (n+1))) :=
  encode t F b c (evolve t F (recover t F c i Z))

def run (t : ℝ) (F : Finset (I×I)) (b c : U) (i : I) : (n : ℕ) → Sq (L (n+1))
  | 0 => encode t F b c (evolve t F (n:=0) (fun _ _ => 1))
  | n+1 => advance t F b c i (run t F b c i n)

theorem encode_ok (ht : 0<t) (lt : t<1) (F : Finset (I×I)) (b c : U)
    (hb : ∀ e∈F,b e.1≠b e.2) (n : ℕ) :
    encode t F b c (square (Pauli149.plane t F) (V t) n) =
      Corner156.fold (dressed t F c n) (scale t F n) := by
  unfold encode dress
  rw [←as_product,←as_product,Corner156.fold,
    ←inverse (positive ht lt F n).ne' (inverse_step t F b hb c n)]

theorem run_ok (ht : 0<t) (lt : t<1) (F : Finset (I×I)) (b c : U)
    (hb : ∀ e∈F,b e.1≠b e.2) (i : I) (n : ℕ) :
    run t F b c i n = Corner156.fold (dressed t F c (n+1)) (scale t F (n+1)) := by
  induction n with
  | zero =>
    have k : (fun _ _ => 1 : Sq (L 0)) = square (Pauli149.plane t F) (V t) 0 := by
      ext u v
      exact (rect_zero _ _ u v).symm
    rw [run,k,evolve,←grow_square,encode_ok ht lt F b c hb]
  | succ n ih =>
    rw [run,advance,ih,recover_ok ht lt,evolve,←grow_square,encode_ok ht lt F b c hb]

theorem all_dressed (ht : 0<t) (lt : t<1) (F : Finset (I×I)) (b c : U)
    (hb : ∀ e∈F,b e.1≠b e.2) (i : I) (n : ℕ) (a : U) :
    dress t F a (recover t F c i (run t F b c i n))=dressed t F a (n+1) := by
  rw [run_ok ht lt F b c hb,recover_ok ht lt,dress,←as_product]

theorem physical (K : ℝ) (ht : 0<Real.tanh K) (lt : Real.tanh K<1) (F : Finset (I×I))
    (b c : U) (hb : ∀ e∈F,b e.1≠b e.2) (i : I) (n : ℕ) :
    let x := Real.tanh K
    let C := recover x F c i (run x F b c i n)
    (∑ p : Bridge156.Field U (n+1), Bridge156.lattice (Bridge156.within K F) (Bridge156.across K) p) =
      Bridge156.factor K F (n+1) * ∑ a,Pauli149.plane x F a * Matrix.trace ((dress x F a C)^4) := by
  simp only [Bridge156.partition,Bridge156.mass,all_dressed ht lt F b c hb]

#print axioms encode_ok
#print axioms run_ok
#print axioms all_dressed
#print axioms physical
end Corner157
