import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Trial30

-- Normalized four-branch star after summing each degree-two spin.
theorem star_gap (r : ℝ) :
    (1+6*r^2+r^4)*(1-2*r^2+r^4)^3-(1-r^4)^4 =
        -16*r^4*(1-r^2)^4 := by ring

-- Equal weights in the high-temperature expansion before joining log components.
theorem connected_coefficient : (1:ℚ) - (6:ℚ)/2 = -2 := by norm_num

-- In the full 3x3 Ising section, each horizontal factor is
-- 1+t*chi(edge). Indexed exactly in the Walsh algebra, sigma_i²=1.
abbrev P := Array Int
def size := 512
def cap := 8
def spin (v : P) (k m : Nat) := v[k*size+m]!
def tab (f : Nat → Nat → Int) : P :=
  Array.ofFn (fun i : Fin 4608 => f (i.val / size) (i.val % size))
def init := tab fun k m => if k==0 && m==0 then 1 else 0
def horizontalEdges : List Nat :=
  [3,6,24,48,192,384,9,18,36,72,144,288]
def hstep (v : P) (e : Nat) : P :=
  tab fun k m => spin v k m + (if k==0 then 0 else spin v (k-1) (m ^^^ e))
def sourceSize (m : Nat) := ((List.range 9).filter m.testBit).length
def layer (v : P) : P :=
  let w := horizontalEdges.foldl hstep v
  tab fun k m => if sourceSize m ≤ k then spin w (k-sourceSize m) m else 0
def tgt := 2+8+32+128
def convolution (v : P) (i j : Nat) :=
  ((List.range 512).map fun a => spin v i a * spin v j (a ^^^ tgt)).sum
-- W0=1, W1=W2=0 implies 2 log(W)=2(W-1)−(W-1)^2 modulo t^9.
def lowTerms (v : P) := (List.range 512).all fun m =>
  spin v 0 m == (if m==0 then 1 else 0) && spin v 1 m == 0 && spin v 2 m == 0
def twiceLog (v : P) (k : Nat) :=
  2 * spin v k tgt - ((List.range (k-1)).map fun i => convolution v (i+1) (k-(i+1))).sum
def audit (v : P) : Bool := lowTerms v &&
  (List.range 8).all (fun j => twiceLog v (j+1) == (if j==7 then -4 else 0))
set_option maxRecDepth 8000 in
theorem full_layers : let a := layer init; let b := layer a
    audit a && audit b && audit (layer b) := by native_decide

-- Doeblin-type comparison for the componentwise a posteriori error certificate.
theorem spread (a b m d : ℝ) (h : a*d ≤ b*(1-m)*d+(b-a))
    (hp : 0<a-b*(1-m)) : d ≤ (b-a)/(a-b*(1-m)) := by
  apply (le_div_iff hp).2
  nlinarith
-- For any one lattice cut, a simple path with endpoints on the same side
-- cannot cross when its entire support uses at most one edge of that cut.
def crosses (a : Bool) : List Bool → Nat
  | [] => 0
  | b::bs => (if a=b then 0 else 1) + crosses b bs
def finish (a : Bool) : List Bool → Bool
  | [] => a
  | b::bs => finish b bs

theorem cut_parity (a : Bool) (bs : List Bool) :
    crosses a bs % 2 = if a=finish a bs then 0 else 1 := by
  induction bs generalizing a with
  | nil => simp [crosses,finish]
  | cons b bs ih =>
    have h := ih b
    simp only [crosses,finish]
    have aux : ∀ (u v w : Bool) (n : Nat),
        n%2=(if v=w then 0 else 1) →
        ((if u=v then 0 else 1)+n)%2=(if u=w then 0 else 1) := by
      intro u v w n hh
      cases u <;> cases v <;> cases w <;> simp_all <;> omega
    exact aux a b (finish b bs) (crosses b bs) h

theorem straight_at_equality (a : Bool) (bs : List Bool)
    (hl : crosses a bs ≤ 1) (hs : finish a bs=a) : crosses a bs=0 := by
  have h := cut_parity a bs
  rw [hs] at h
  simp at h
  omega

theorem branch_degree (t : ℝ) (L : ℕ) :
    (t^(L+1))^4 = t^(4*L+4) := by
  rw [← pow_mul]
  congr 1
  omega
end Trial30



