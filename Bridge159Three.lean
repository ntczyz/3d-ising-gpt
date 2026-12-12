import Bridge159
open Finset Tile148 Mirror150 Bridge155 Corner155 Corner156
open Pauli149 (plane pair)
open scoped BigOperators Matrix
noncomputable section
namespace Bridge159
abbrev U := Config (Fin 3)
def F : Finset (Fin 3 × Fin 3) := {(0,1),(1,2)}
def R (x : U) : U := fun i => x (Fin.rev i)
variable {n : ℕ}

theorem R_sq : Function.Involutive R := by
  intro x
  funext i
  simp [R]

theorem D_R (t : ℝ) (a : U) : plane t F (R a)=plane t F a := by
  have h : (0,1) ≠ ((1,2) : Fin 3 × Fin 3) := by decide
  simp [F,plane,pair,h,R,show Fin.rev (0:Fin 3)=2 from rfl,
    show Fin.rev (1:Fin 3)=1 from rfl,show Fin.rev (2:Fin 3)=0 from rfl]
  ring

theorem V_R (t : ℝ) (a b : U) : V t (R a) (R b)=V t a b := by
  exact Equiv.prod_comp (Fin.revPerm (n:=3)) (fun i => edge t (a i) (b i))

theorem wire_three {m : ℕ} (hm : 0<m) (t : ℝ) (c : U) (B : Finset (Fin n))
    (x : Line U n) :
    wire (plane t F) (V t) c (move R m B x)=wire (plane t F) (V t) c x :=
  wire_move hm _ _ (D_R t) (V_R t) c B x

def reflect (x : Line U n) : Line U n := fun i => R (x i)

theorem square_R (t : ℝ) (n : ℕ) (x y : Line U n) :
    square (plane t F) (V t) n (reflect x) (reflect y)=square (plane t F) (V t) n x y := by
  have inv : Function.Involutive (fun p : Line (Line U n) n => fun i => reflect (p i)) :=
    fun p => funext fun i => funext fun j => R_sq (p i j)
  symm
  apply Fintype.sum_equiv (Equiv.ofBijective _ inv.bijective)
  intro p
  change grid (plane t F) (V t) x y p =
    grid (plane t F) (V t) (reflect x) (reflect y) (fun i => reflect (p i))
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  intro j _
  have e : before (reflect x) (fun i => reflect (p i)) i j=R (before x p i j) := by
    unfold before
    split <;> rfl
  have f : before (reflect y i) (reflect (p i)) j=R (before (y i) (p i) j) := by
    unfold before
    split <;> rfl
  rw [e,f,show (fun k => reflect (p k)) i j=R (p i j) from rfl,D_R,V_R,V_R]

theorem dressed_move {m : ℕ} (hm : 0<m) (t : ℝ) (c : U) (B : Finset (Fin n))
    (x y : Line U n) :
    dressed t F c n (move R m B x) y - dressed t F c n x (move R m B y) =
      wire (plane t F) (V t) c x *
        (square (plane t F) (V t) n (move R m B x) y -
          square (plane t F) (V t) n x (move R m B y)) := by
  rw [dressed,dressed,wire_three hm,mul_sub]

#print axioms R_sq
#print axioms wire_three
#print axioms square_R
#print axioms dressed_move
end Bridge159
