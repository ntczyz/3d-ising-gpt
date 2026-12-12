import Fold164GrayBound
open Classical
noncomputable section
namespace Fold164.Gray
variable {n : ℕ}

inductive Move (n : ℕ)
  | x (i : Fin n)
  | y (i : Fin n)
  | z (i : Fin n)

structure Stage (n : ℕ) where
  a : List (Fin n)
  b : List (Fin n)
  c : List (Fin n)

def start (n : ℕ) : Stage n := ⟨[],[],[]⟩
def depth (s : Stage n) := s.a.length+s.b.length+s.c.length

def advance (s : Stage n) : Move n → Stage n
  | .x i => ⟨i::s.a,s.b,s.c⟩
  | .y i => ⟨s.a,i::s.b,s.c⟩
  | .z i => ⟨s.a,s.b,i::s.c⟩

theorem deeper (s : Stage n) (m : Move n) :
    depth (advance s m)=depth s+1 := by
  cases m <;> simp [depth,advance] <;> omega

def fee (s : Stage n) : Move n → ℝ
  | .x i => charge s.a s.b s.c i
  | .y i => charge s.b s.c s.a i
  | .z i => charge s.c s.a s.b i

theorem first (m : Move n) :
    fee (start n) m=(2*side n-4)*(side n)^2 := by
  cases m <;> simp only [fee,start,charge,net,fresh,first_axis] <;> ring

theorem next (s : Stage n) (m : Move n) (e : 0 < depth s) :
    0 ≤ fee s m ∧ ((3-(depth s:ℝ))*(side n-1)-1)*(side n)^2 ≤ fee s m := by
  unfold depth at *
  push_cast
  cases m with
  | x i =>
    have z := lower_charge s.a s.b s.c i e
    exact ⟨z.1, by rw [fee];linarith only [z.2]⟩
  | y i =>
    have z := lower_charge s.b s.c s.a i (by omega)
    exact ⟨z.1, by rw [fee];linarith only [z.2]⟩
  | z i =>
    have w := lower_charge s.c s.a s.b i (by omega)
    exact ⟨w.1, by rw [fee];linarith only [w.2]⟩

def cost (s : Stage n) : List (Move n) → ℝ
  | [] => 0
  | m::l => (fee s m + cost (advance s m) l) / 2

theorem tail_nonneg (s : Stage n) (l : List (Move n)) (e : 0 < depth s) :
    0 ≤ cost s l := by
  induction l generalizing s with
  | nil => exact le_rfl
  | cons m l ih =>
    rw [cost]
    exact div_nonneg (add_nonneg (next s m e).1 (ih _ (by rw [deeper]; omega))) (by norm_num)

def optimum (n : ℕ) := 1+13*(side n)^3/8-3*(side n)^2

theorem minimum (a b c : Move n) (tail : List (Move n)) :
    optimum n ≤ 1+cost (start n) (a::b::c::tail) := by
  let s := advance (start n) a
  let t := advance s b
  have e : depth s=1 := by rw [show s=advance (start n) a from rfl,deeper];rfl
  have g : depth t=2 := by rw [show t=advance s b from rfl,deeper,e]
  have v := (next s b (by omega)).2
  have w := (next t c (by omega)).2
  rw [e] at v
  rw [g] at w
  norm_num at v w
  have q := tail_nonneg (advance t c) tail (by rw [deeper]; omega)
  rw [cost,cost,cost,first,optimum]
  change _ ≤ 1+(_+(fee s b+(fee t c+cost (advance t c) tail)/2)/2)/2
  linarith only [v,w,q]

#print axioms minimum
end Fold164.Gray
