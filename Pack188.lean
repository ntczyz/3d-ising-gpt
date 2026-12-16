import Mathlib.Tactic.Ring

/-! A transfer step on packed Walsh coordinates. Values in a block
are Kronecker encodings of nonnegative polynomials. Before a shift,
drop terms past the requested order. bits is sites-1: deleting the
lowest bit of an even mask is bijective. All examples use bits ≤ 7. -/
namespace Pack188

structure Layout where
  bits : ℕ
  width : ℕ
  digits : ℕ

def repeatBits (a d : ℕ) : ℕ → ℕ
  | 0 => a
  | k+1 => let r := repeatBits a d k
           r + (r <<< (d*2^k))

def pop : ℕ → ℕ → ℕ
  | 0,_ => 0
  | m+1,j => j%2 + pop m (j/2)

namespace Layout
variable (c : Layout)

def B := 2^c.width
def W := c.width*c.digits
def mask (j : ℕ) := repeatBits ((1 <<< (c.W*2^j))-1) (2*c.W*2^j) (c.bits-1-j)

def swap (j v : ℕ) :=
  let d := c.W*2^j
  ((v &&& c.mask j) <<< d) + ((v >>> d) &&& c.mask j)

def flip (edge v : ℕ) : ℕ :=
  (List.range c.bits).foldl (fun z i => if (edge >>> i)%2=1 then c.swap i z else z) v

def weights (k : ℕ) :=
  (List.range (2^c.bits)).foldl (fun r j =>
    let h := pop c.bits j
    if h+h%2=k then r + (1 <<< (c.W*j)) else r) 0

def upBlock (k v : ℕ) :=
  (v &&& (c.weights k * ((1 <<< (c.width*(c.digits-k)))-1))) <<< (c.width*k)

def up (v : ℕ) :=
  (v % (1 <<< c.W)) + c.upBlock 2 v + c.upBlock 4 v +
    c.upBlock 6 v + (if c.bits ≥ 7 then c.upBlock 8 v else 0)

def low := repeatBits ((1 <<< (c.width*(c.digits-1)))-1) c.W c.bits
def step (v edge : ℕ) := v + ((c.flip edge v &&& c.low) <<< c.width)

def levels (edges : List ℕ) (v : ℕ) : ℕ → ℕ
  | 0 => v
  | h+1 => edges.foldl c.step (c.up (levels edges v h))

def evals (edges : List ℕ) (root pad n : ℕ) : ℕ × ℕ × ℕ :=
  let u := c.levels edges 1 (pad+1)
  let w := c.levels edges (c.flip root u) n
  let z := c.levels edges 1 (2*pad+n+1) % (1 <<< c.W)
  let e := c.levels edges w pad % (1 <<< c.W)
  let f := c.levels edges (c.flip root w) pad % (1 <<< c.W)
  (z,e,f)

def digit (x d : ℕ) := x / c.B^d % c.B

def agrees (edges : List ℕ) (root pad n pos neg : ℕ) : Bool :=
  let (z,e,w) := c.evals edges root pad n
  (z*w+neg*z*z) % (1 <<< c.W) == (e*e+pos*z*z) % (1 <<< c.W)

end Layout

/-- Low digits decode by Euclidean division when there is no carry. -/
theorem lowDigit (a y b : ℕ) (h : a < b) :
    (a+b*y)%b = a := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]

theorem skipDigit (a y b : ℕ) (h : a < b) :
    (a+b*y)/b = y := by
  rw [Nat.add_mul_div_left _ _ (by omega : 0 < b),Nat.div_eq_of_lt h,zero_add]

#print axioms lowDigit
#print axioms skipDigit
end Pack188
