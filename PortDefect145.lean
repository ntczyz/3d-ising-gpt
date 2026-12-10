import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace PortDefect145
def bit (n : ℕ) := 2^n

/-- Six physical square faces: three time gaps for each of two added columns. -/
def face (i j : ℕ) :=
  bit (3*i+j)+bit (3*(i+1)+j)+bit (9+4*i+j)+bit (10+4*i+j)

def cycles : List ℕ := (List.range 6).foldl
  (fun xs k => xs ++ xs.map (fun e => e ^^^ face (k/3) (k%3))) [0]

def cnt (x offset len : ℕ) :=
  ((List.range len).filter (fun i => x.testBit (offset+i))).length

def code (v a b : ℕ) := v+19*a+171*b

def monomials (centrePath : ℕ) := cycles.map fun c =>
  let e := c ^^^ (8*centrePath)
  code (cnt e 0 9) (cnt e 9 4) (cnt e 13 4)

abbrev Coeff := List (ℕ × ℤ)
def pair (i j : ℕ) (sign : ℤ) : Coeff :=
  (monomials i).bind (fun x => (monomials j).map (fun y => (x+y,sign)))

def lhs := pair 0 5 1 ++ pair 1 4 (-1) ++ pair 3 6 1 ++ pair 7 2 (-1)

/-- Four weighted crossings and the seven binomial factors. -/
def rhs : Coeff := [code 0 2 0,code 0 0 2,code 2 0 0,code 2 0 0,
  code 2 0 0,code 2 2 0,code 2 0 2].foldl
    (fun xs k => xs ++ xs.map (fun e => (e.1+k,-e.2))) [(code 4 2 2,4)]
def hist (l : Coeff) := l.foldl (fun (a : Array ℤ) e =>
    a.set! e.1 (a[e.1]!+e.2)) (Array.mkArray (19*9*9) 0)

theorem same_coefficients : hist lhs = hist rhs := by native_decide

theorem codes_unique (v a b w c d : ℕ) (hv : v<19) (hw : w<19)
    (ha : a<9) (hc : c<9) (h : code v a b = code w c d) :
    v=w ∧ a=c ∧ b=d := by unfold code at h; omega

theorem positive (A B V : ℝ) (ha : 0<A) (hb : 0<B) (hv : 0<V)
    (hA : A<1) (hB : B<1) (hV : V<1) :
    0 < 4*A*B*V^2*(1-A)*(1-B)*(1-V)^3*(1-A*V)*(1-B*V) := by
  have av : A*V<1 := lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left hV.le ha.le) hA
  have bv : B*V<1 := lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left hV.le hb.le) hB
  have h1 := sub_pos.mpr hA
  have h2 := sub_pos.mpr hB
  have h3 := sub_pos.mpr hV
  have h4 := sub_pos.mpr av
  have h5 := sub_pos.mpr bv
  positivity

#print axioms same_coefficients
#print axioms codes_unique
#print axioms positive
end PortDefect145
