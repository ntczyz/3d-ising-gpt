import Mathlib.Data.Matrix.Notation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace ChargeScan144.Pauli

variable {R : Type*} [CommRing R]
abbrev Two (R : Type*) := Matrix (Fin 2) (Fin 2) R
def U (g h : R) : Two R := !![g,h;h,g]
def word (b c : Bool) : Two R :=
  match b,c with
  | false,false => !![1,0;0,1]
  | true,false => !![1,0;0,-1]
  | false,true => !![0,1;1,0]
  | true,true => !![0,1;-1,0]

def bit (z : Bool) : Fin 2 := if z then 1 else 0

def phase (b z : Bool) : R := if b && z then -1 else 1

/-- b marks X or J, c marks Z or J, z is the negative row spin and f
the flipped bit. h -> -h gives the other physical conjugation. -/
theorem one_letter (g h : R) (unit : g^2-h^2=1) (b c z f : Bool) :
    (U g h * (word b c : Two R) * U g (-h)) (bit z) (bit (xor z f)) =
      phase b z * (if b then (if f=c then g^2+h^2 else -(2*g*h))
        else if f=c then 1 else 0) := by
  cases b <;> cases c <;> cases z <;> cases f <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,U,word,bit,phase] <;>
    first | (linear_combination unit) | (linear_combination -unit) | ring

structure Site where
  b : Bool
  c : Bool
  z : Bool
  f : Bool

def permitted (s : Site) := s.b || (s.f==s.c)
def stableB (s : Site) : ℕ := if s.b && (s.c==s.f) then 1 else 0
def changed (s : Site) : ℕ := if s.c != s.f then 1 else 0
def localWeight (c a : R) (s : Site) := phase s.b s.z *
  (if s.b then (if s.c=s.f then c else a) else if s.c=s.f then 1 else 0)

theorem word_weight (c a : R) (ss : List Site) (ok : ∀ s∈ss,permitted s=true) :
    (ss.map (localWeight c a)).prod =
    (ss.map (fun s => phase s.b s.z)).prod *
      c^(ss.map stableB).sum * a^(ss.map changed).sum := by
  induction ss with
  | nil => simp
  | cons s t ih =>
    have h := ok s (by simp)
    have tail := ih (fun u hu => ok u (by simp [hu]))
    rcases s with ⟨b,x,z,f⟩
    cases b <;> cases x <;> cases z <;> cases f <;>
      simp [permitted] at h <;>
      simp [List.map_cons,localWeight,stableB,changed,phase,tail,pow_add] <;> ring

theorem bad_word (c a : R) (ss : List Site) (bad : ∃ s∈ss, permitted s=false) :
    (ss.map (localWeight c a)).prod=0 := by
  induction ss with
  | nil => simp at bad
  | cons s ss ih =>
    rcases bad with ⟨t,ht,h⟩
    rcases List.mem_cons.mp ht with e|hit
    · subst t
      rcases s with ⟨b,x,z,f⟩
      cases b <;> cases x <;> cases z <;> cases f <;>
        simp [permitted,localWeight,phase] at h ⊢
    · simp [ih ⟨t,hit,h⟩]

#print axioms one_letter
#print axioms word_weight
#print axioms bad_word
end ChargeScan144.Pauli
