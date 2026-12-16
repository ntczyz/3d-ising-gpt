import Frobenius193
/-! The slice equation on a binary torus. Neither periodicity nor unique
continuation is assumed: both are proved from the nearest-slice rule. -/
namespace Layers193
open Frobenius193 (F vanish)
variable {U : Type*}
abbrev Plane (U : Type*) := U → F
variable (B : Plane U → Plane U)

theorem cancel (x : Plane U) : x+x=0 := by funext i;exact vanish (x i)
theorem right (x y : Plane U) : (x+y)+y=x := by rw [add_assoc,cancel,add_zero]
theorem same (x y : Plane U) (e : x+y=0) : x=y :=
  add_right_cancel (e.trans (cancel y).symm)

def seqn (x y : Plane U) : ℕ → Plane U
  | 0 => x
  | 1 => y
  | n+2 => B (seqn x y (n+1)) + seqn x y n

def wave (x y : Plane U) (t : ℤ) : Plane U :=
  if 0≤t then seqn B x y t.toNat else seqn B x (B x+y) (-t).toNat

theorem pos (x y : Plane U) (n : ℕ) :
    wave B x y n=seqn B x y n := by simp [wave]
theorem neg (x y : Plane U) (n : ℕ) :
    wave B x y (-(n:ℤ))=seqn B x (B x+y) n := by
  cases n with
  | zero => simp [wave,seqn]
  | succ n =>
    rw [wave,if_neg (by omega)]
    simp

def Harmonic (h : ℤ → Plane U) := ∀ t,h (t+1)+h (t-1)=B (h t)

theorem extends_pair (x y : Plane U) : Harmonic B (wave B x y) := by
  intro t
  rcases lt_trichotomy t 0 with lt|eq|gt
  · obtain ⟨k,hk⟩ : ∃ k:ℕ,t= -((↑(k+1:ℕ)):ℤ) := ⟨(-t-1).toNat, by rw [Nat.cast_add,Nat.cast_one,Int.toNat_of_nonneg (by omega : 0 ≤ -t-1)]; omega⟩
    rw [show t+1= -(k:ℤ) by omega, show t-1= -((↑(k+2:ℕ)):ℤ) by omega,hk]
    simp only [neg,seqn]
    rw [add_comm,right]
  · subst t
    change wave B x y (↑(1:ℕ))+wave B x y (-(↑(1:ℕ)))=B (wave B x y (↑(0:ℕ)))
    rw [pos,neg,pos,seqn,seqn,seqn,add_comm,right]
  · obtain ⟨k,hk⟩ : ∃ k:ℕ,t=(↑(k+1:ℕ):ℤ) := ⟨(t-1).toNat, by rw [Nat.cast_add,Nat.cast_one,Int.toNat_of_nonneg (by omega : 0 ≤ t-1)]; omega⟩
    rw [show t+1= (↑(k+2:ℕ):ℤ) by omega, show t-1= (k:ℤ) by omega,hk]
    simp only [pos,seqn]
    rw [right]

theorem unique (h : ℤ → Plane U) (hh : Harmonic B h) :
    h=wave B (h 0) (h 1) := by
  have f : ∀ n:ℕ,h n=seqn B (h 0) (h 1) n := by
    refine Nat.twoStepInduction ?_ ?_ ?_
    · simp [seqn]
    · simp [seqn]
    · intro n a b
      have H := hh ((n:ℤ)+1)
      rw [show (n:ℤ)+1-1=n by omega] at H
      rw [seqn,←b,←a]
      rw [show (↑(n+1:ℕ):ℤ)=(n:ℤ)+1 by omega,show (↑(n+2:ℕ):ℤ)=(n:ℤ)+1+1 by omega,←H,right]
  have g : ∀ n:ℕ,h (-(n:ℤ))=seqn B (h 0) (B (h 0)+h 1) n := by
    refine Nat.twoStepInduction ?_ ?_ ?_
    · simp [seqn]
    ·
      have H := hh 0
      norm_num at H
      rw [seqn,←H,add_comm (h 1),right]
      norm_num
    · intro n a b
      have H := hh (-(↑(n+1:ℕ):ℤ))
      rw [show -(↑(n+1:ℕ):ℤ)+1= -(n:ℤ) by omega,
          show -(↑(n+1:ℕ):ℤ)-1= -(↑(n+2:ℕ):ℤ) by omega] at H
      rw [seqn,←b,←a,←H,add_comm (h (-(n:ℤ))),right]
  funext t
  by_cases ht : 0≤t
  · have he := (f t.toNat).trans (pos B (h 0) (h 1) t.toNat).symm
    rwa [Int.toNat_of_nonneg ht] at he
  · have he := (g (-t).toNat).trans (neg B (h 0) (h 1) (-t).toNat).symm
    rwa [Int.toNat_of_nonneg (by omega : 0 ≤ -t), neg_neg] at he

theorem plus (lin : ∀ x y,B (x+y)=B x+B y) (m : ℕ) (x y : Plane U) :
    B^[m] (x+y)=B^[m] x + B^[m] y := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply',ih,lin]

theorem doubled (lin : ∀ x y,B (x+y)=B x+B y) (h : ℤ → Plane U)
    (hh : Harmonic B h) (r : ℕ) (t : ℤ) :
    h (t+(2:ℤ)^r)+h (t-(2:ℤ)^r)=B^[2^r] (h t) := by
  induction r generalizing t with
  | zero => simpa using hh t
  | succ r ih =>
    rw [pow_succ (2:ℕ),Nat.mul_two,Function.iterate_add_apply,←ih t,
      plus B lin,←ih,←ih,pow_succ]
    generalize (2:ℤ)^r=n
    rw [show t+n+n=t+n*2 by omega,show t+n-n=t by omega,
      show t-n+n=t by omega,show t-n-n=t-n*2 by omega]
    rw [←add_assoc,right]

theorem periodic (lin : ∀ x y,B (x+y)=B x+B y) (h : ℤ → Plane U)
    (hh : Harmonic B h) (r : ℕ) (nil : ∀ x,B^[2^r] x=0) (t : ℤ) :
    h (t+(2:ℤ)^(r+1))=h t := by
  have z := doubled B lin h hh r (t+(2:ℤ)^r)
  rw [nil,add_sub_cancel_right,show t+2^r+2^r=t+2^(r+1) by ring] at z
  exact same _ _ z

#print axioms extends_pair
#print axioms unique
#print axioms doubled
#print axioms periodic
end Layers193
