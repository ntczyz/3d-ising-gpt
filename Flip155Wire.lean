import Flip155
import Corner155
open Finset Tile148 Pauli149 Mirror150 Bridge155 Corner155
open scoped BigOperators Matrix
noncomputable section
namespace Flip155
variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
local notation "U" => Config I

def opp (b : U) : U := fun i => !(b i)

theorem opp_opp (b : U) : opp (opp b)=b := by funext i;simp [opp]
theorem opp_edge (F : Finset (I×I)) (b : U) (hb : ∀ e∈F,b e.1≠b e.2) :
    ∀ e∈F,opp b e.1≠opp b e.2 := by
  intro e he
  have p := hb e he
  cases m : b e.1 <;> cases n : b e.2 <;> simp [opp,m,n] at p ⊢

def alt : {n : ℕ} → U → Line U n → Line U n
  | 0,_,u => u
  | _+1,b,u => Fin.cons (Tile148.flip b (u 0)) (alt (opp b) (Fin.tail u))

theorem alt_cons (b x : U) (u : Line U n) :
    alt b (Fin.cons x u)=Fin.cons (Tile148.flip b x) (alt (opp b) u) := by
  simp [alt]

theorem alt_sq (b : U) : Function.Involutive (alt (n:=n) b) := by
  intro u
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [←Fin.cons_self_tail u,alt_cons,alt_cons,ih,Tile148.flip_twice]

def twist (b : U) (C : Sq (Line U n)) : Sq (Line U n) := fun u v => C (alt b u) (alt b v)

theorem twist_mul (b : U) (C D : Sq (Line U n)) :
    twist b (C*D)=twist b C*twist b D := by
  ext u v
  exact (Equiv.sum_comp (Equiv.ofBijective _ (alt_sq (n:=n) b).bijective)
    (fun y => C (alt b u) y * D y (alt b v))).symm

def sign (u : Line U n) := ∏ i,parity (u i)

theorem sign_cons (x : U) (u : Line U n) :
    sign (Fin.cons x u)=parity x * sign u := by
  rw [sign,Fin.prod_univ_succ]
  simp [sign]

def dPair (t : ℝ) (F : Finset (I×I)) := (1-t^2)^F.card
def vPair (I : Type*) [Fintype I] (t : ℝ) := ((1-t^2)/4)^Fintype.card I
def wirePair (t : ℝ) (F : Finset (I×I)) (n : ℕ) := (dPair t F*vPair I t)^n

theorem wire_cons (D : U → ℝ) (V : U → U → ℝ) (a x : U) (u : Line U n) :
    wire D V a (Fin.cons x u)=D x*V a x*wire D V x u := by
  rw [wire,Fin.prod_univ_succ]
  simp only [wire,before_zero,Fin.cons_zero,Fin.cons_succ,before_cons]

theorem wire_pair (t : ℝ) (F : Finset (I×I)) (b : U) (hb : ∀ e∈F,b e.1≠b e.2)
    (a : U) (u : Line U n) :
    wire (plane t F) (V t) a u *
      wire (plane t F) (V t) (Tile148.flip b a) (alt (opp b) u) = wirePair t F n := by
  induction n generalizing a b with
  | zero => simp [wire,wirePair]
  | succ n ih =>
    rw [←Fin.cons_self_tail u,alt_cons,wire_cons,wire_cons]
    let x := u 0
    let y := Fin.tail u
    have p : plane t F x*plane t F (Tile148.flip (opp b) x)=dPair t F :=
      plane_pair t F (opp b) (opp_edge F b hb) x
    have q : V t a x*V t (Tile148.flip b a) (Tile148.flip (opp b) x)=vPair I t :=
      vertical_pair t b a x
    have r := ih (opp b) (opp_edge F b hb) x y
    rw [show wirePair t F (n+1)=dPair t F*vPair I t*wirePair t F n from pow_succ' _ _,
      ←r,←p,←q]
    dsimp only [x,y]
    ring

theorem kernel_fix (t : ℝ) (b : U) (n : ℕ) :
    twist b (kernel (V t) n)=kernel (V t) n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    ext u v
    have e : kernel (V t) n (alt (opp b) (Fin.tail u)) (alt (opp b) (Fin.tail v))=
        kernel (V t) n (Fin.tail u) (Fin.tail v) :=
      congrArg (fun A => A (Fin.tail u) (Fin.tail v)) (ih (opp b))
    rw [twist,kernel,kernel,Fin.prod_univ_succ,Fin.prod_univ_succ]
    simp only [alt,Fin.cons_zero,Fin.cons_succ,←vertical_same]
    rw [kernel,kernel] at e
    rw [e]
    rfl

theorem kernel_sym (t : ℝ) (n : ℕ) :
    (kernel (V (I:=I) t) n)ᵀ=kernel (V t) n := by
  ext u v
  rw [Matrix.transpose_apply,kernel,kernel]
  exact prod_congr rfl (fun i _ => congrArg (fun A : Mat I => A (u i) (v i)) (V_symm t))

theorem kernel_signed (t : ℝ) (n : ℕ) :
    kernel (V (I:=I) t) n * Matrix.diagonal sign * kernel (V t) n =
      t^(Fintype.card I*n) • Matrix.diagonal sign := by
  ext u v
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,kernel,sign,
    Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_apply,←prod_mul_distrib]
  have p := prod_univ_sum (fun _ : Fin n => (univ : Finset U))
    (fun i y => V t (u i) y*parity y*V t y (v i))
  rw [Fintype.piFinset_univ] at p
  rw [←p]
  simp only [vertical_parity,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,pow_mul]
  by_cases e : u=v
  · simp [e]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp e
  have h : (∏ j,if u j=v j then (1:ℝ) else 0)=0 :=
    prod_eq_zero (mem_univ i) (if_neg hi)
  rw [if_neg e,h,mul_zero,mul_zero]

#print axioms alt_sq
#print axioms wire_pair
#print axioms kernel_fix
#print axioms kernel_signed
end Flip155
