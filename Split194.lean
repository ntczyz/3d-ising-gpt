import Frobenius193
/-! A coarse lattice is the image of a doubling homomorphism. The
identity is valid even when two neighbours coincide (last bit). -/
namespace Split194
open Frobenius193 (F square)
open Finset
open scoped BigOperators
variable {G H I : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq I]
variable (S : Finset I) (t : I → G) (s : I → H) (e : H →+ G)
def part (u : G) (x : G → F) (h : H) := x (u+e h)
abbrev A {G I : Type*} [AddCommGroup G] [DecidableEq I] (S : Finset I) (t : I → G) := Frobenius193.apply S t

theorem two (de : ∀ i,e (s i)=t i+t i) (u : G) (x : G → F) :
    part e u (A S t (A S t x)) = A S s (part e u x) := by
  unfold A
  rw [square]
  funext h
  simp only [part,Frobenius193.apply,map_add,de,add_assoc]

theorem twice (de : ∀ i,e (s i)=t i+t i) (u : G) (x : G → F) (m : ℕ) :
    part e u ((A S t)^[2*m] x) = (A S s)^[m] (part e u x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ,Function.iterate_add_apply,ih,
      Function.iterate_succ_apply (A S s),show (A S t)^[2] x=A S t (A S t x) by rfl,
      two S t s e de]

-- A site is written as u+e h for a digit vector u and a coarse site h.
theorem descent (de : ∀ i,e (s i)=t i+t i) (D : Set G)
    (cover : ∀ x:G,∃ u∈D,∃ h:H,x=u+e h) (m : ℕ) (x : G → F) :
    (A S t)^[2*m+1] x=0 ↔
       ∀ u∈D,(A S s)^[m] (part e u (A S t x))=0 := by
  simp only [Function.iterate_succ_apply (A S t),←twice S t s e de]
  constructor
  · intro h u _
    rw [h];rfl
  · intro h
    funext v
    obtain ⟨u,hu,b,rfl⟩ := cover v
    exact congrFun (h u hu) b

theorem exponent (r : ℕ) : 2^(r+1)-1 = 2*(2^r-1)+1 := by
  have h : 0<(2:ℕ)^r := by exact Nat.pow_pos (by decide)
  rw [pow_succ]
  omega

theorem bounded (b c u : ℤ) (hb : 0≤b ∧ b≤1) (hc : -1≤c ∧ c≤1)
    (hu : -1≤u ∧ u≤1) :
    -1≤(b+c+u)/2 ∧ (b+c+u)/2≤1 ∧
    b+c+u=2*((b+c+u)/2)+(b+c+u)%2 := by omega

theorem time (d c u : ℤ) (hd : -1≤d ∧ d≤1) (hc : -2≤c ∧ c≤0)
    (hu : 0≤u ∧ u≤2) (even : (d+c-u)%2=0) :
    -2≤(d+c-u)/2 ∧ (d+c-u)/2≤0 := by omega

theorem coarse (d c u n : ℤ) (even : (d+c-u)%2=0) :
    (2*n+d+c-u)/2=n+(d+c-u)/2 ∧ 2*(n+(d+c-u)/2) = 2*n+d+c-u := by omega

#print axioms two
#print axioms twice
#print axioms descent
#print axioms exponent
#print axioms bounded
#print axioms time
#print axioms coarse
end Split194
