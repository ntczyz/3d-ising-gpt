import Channel52
namespace Quintic53

def coeff : List Int := [1,-2553760,639336394752,-49814556345630720,
  1080818910744859901952,-6153532355381211923742720]
def entry (down : Bool) (i j : Nat) : Int :=
  ((List.range 16).filter (fun m => ((List.range 4).filter m.testBit).length == j)).foldl
    (fun acc m =>
      let dist := ((List.range 4).filter fun k => (decide (k<i)) != m.testBit k).length
      let energy := if down then 4+2*i else 4*i
      acc + (2:Int)^(21-energy-dist)) 0

def pencil (x : Int) (i j : Nat) : Int :=
  (if i=j then x*x else 0) - x*(entry false i j+entry true i j) +
  3*((List.range 5).map (fun k => entry false i k * entry true k j)).sum / 4

def det (f : Nat → Nat → Int) : Nat → Nat → List Nat → Int
  | 0, _, _ => 1
  | fuel+1, i, cs => (cs.enum.map (fun (k,c) => (-1:Int)^k * f i c *
        det f fuel (i+1) (cs.erase c))).sum

def expanded (x : Int) := (coeff.enum.map (fun (k,c) =>
  c*x^k*(x*x+15925248)^(5-k))).sum

theorem det_samples : (List.range 11).all (fun n =>
    det (pencil n) 5 0 (List.range 5) == expanded n) = true := by native_decide

-- Reductions of the physical quintic, coefficients in decreasing order.
theorem residues : coeff.map (fun a => a%19)=[1,11,6,4,16,5] ∧
    coeff.map (fun a => a%5)=[1,0,2,0,2,0] := by decide

def hor (x : Nat) := ([1,11,6,4,16,5] : List Nat).foldl (fun v c => (v*x+c)%19) 0
-- Reduce by X^2 + a X + b; the entries represent constant and linear terms.
def rem2 (a b : Nat) := ([1,11,6,4,16,5] : List Nat).foldl
  (fun (v : Nat × Nat) c => ((c+(19-b)*v.2)%19,(v.1+(19-a)*v.2)%19)) (0,0)

theorem mod19_tests : (List.range 19).all (fun x => hor x != 0) = true ∧
    (List.range 19).all (fun a => (List.range 19).all (fun b => rem2 a b != (0,0))) = true := by
  native_decide

theorem mod5_identity (x : ℤ) :
    x^5+2*x^3+2*x - x*(x-1)*(x+1)*(x^2-2) = 5*x^3 := by ring

theorem nonsquare : (List.range 5).all (fun x => x^2%5 != 2)=true := by decide
end Quintic53
namespace Quintic53
def factors17 (x : ℤ) := (x^2-5*x+5)*(x^2-5)^2*(x^4+2*x^3+x^2-7*x+8)
theorem mod17_certificate :
    (List.range 17).all (fun n => (expanded n)%17 == factors17 n%17) = true ∧
    (List.range 17).all (fun n => factors17 n%17 != 0) = true := by native_decide

-- All center excursions are incorporated by clearing the exact Schur complement.
theorem pencil_clear {R : Type*} [Ring R] (u a b y r : R)
    (ua : u*a=a*u) (yb : a*y=y*a) (hr : r*(u-b)=b) :
    (u-a-a*y*r)*(u-b) = u*u-u*(a+b)+(1-y)*(a*b) := by
  have h : a*y*r*(u-b)=a*y*b := by rw [mul_assoc (a*y),hr]
  rw [sub_mul (u-a),h]
  simp only [sub_mul,mul_sub,mul_add,one_mul,ua,yb,mul_assoc]
  abel
end Quintic53

