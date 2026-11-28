import Hidden31
namespace Wheel32
open Hidden31

-- The deconvolved boundary weight for either of the two configurations
-- with two aligned ring bonds, two opposed bonds. u may depend on K.
theorem ring_invariant (q u : ℝ) :
    2*q*((q+q^3)*(1-u^2)^2) = (1+q^2)*(2*q^2*(1-u^2)^2) := by ring
theorem invert_end {a b t : ℝ} (h : 0<t) (n : ℕ)
    (eq : t^n*a=t^n*b) : a=b := mul_left_cancel₀ (pow_ne_zero n h.ne') eq

def cuts (x : Nat) := (edges.filter fun e => sourceSize (x &&& e)==1).length
def frequencies (mask : Nat) : List Int := Id.run do
  let pop := Array.ofFn fun x : Fin 512 => sourceSize x.val
  let h := Array.ofFn fun x : Fin 512 => cuts x.val
  let mut row : Array Int := Array.mkArray 34 0
  for x in List.range 512 do
    if (x &&& crossMask)==mask then
      for y in List.range 512 do
        let k := h[x]!+h[y]!+pop[x ^^^ y]!
        row := row.modify k (·+1)
  return row.toList

theorem two_rows :
    frequencies 2=[0,0,0,0,1,2,7,17,28,80,185,327,616,1085,1570,1990,2284,2284,
    1990,1570,1085,616,327,185,80,28,17,7,2,1,0,0,0,0] ∧
    frequencies 34=[0,0,0,0,0,0,0,2,26,78,138,280,588,996,1480,2068,2536,2536,
    2068,1480,996,588,280,138,78,26,2,0,0,0,0,0,0,0] := by native_decide
def h14 (q : ℝ) := q^14+q^13+8*q^12+2*q^11+11*q^10+13*q^9+12*q^8+
  12*q^6+13*q^5+11*q^4+2*q^3+8*q^2+q+1
theorem residual (q : ℝ) :
    2*q * poly (frequencies 2) q - (1+q^2)*poly (frequencies 34) q =
    2*q^5*(1-q)^4*(1+q)^5*(1+q^2)*h14 q := by
  rw [two_rows.1,two_rows.2]
  simp [poly,h14]
  ring
theorem positive_residual {q : ℝ} (h : 0<q) (j : q<1) :
    (1+q^2)*poly (frequencies 34) q < 2*q * poly (frequencies 2) q := by
  apply sub_pos.mp
  rw [residual]
  have u := sub_pos.mpr j
  unfold h14
  positivity

-- All 256 wheel subgraphs separated by parity source, spoke count, rim count.
abbrev Term := Nat × Nat × Nat
def terms (es : List (Nat × Bool)) : List Term :=
  es.foldl (fun l e => l ++ l.map (fun v =>
    (v.1 ^^^ e.1,v.2.1 + (if e.2 then 0 else 1),v.2.2 + (if e.2 then 1 else 0))))
    [(0,0,0)]
def allTerms := terms ([(18,false),(48,false),(144,false),(24,false),
                        (34,true),(160,true),(136,true),(10,true)])
def slice (s k : Nat) := allTerms.filter fun v =>
  v.1==s && sourceSize s+v.2.1+2*v.2.2==k
-- For u=t²(1+a t²+...), read coefficient k, the uncorrected k+2,
-- and the total rim edges that each contribute one factor a at k+2.
def profile (s k : Nat) :=
  ((slice s k).length, (slice s (k+2)).length, ((slice s k).map fun v => v.2.2).sum)
theorem wheel_profiles : profile 34 4=(2,2,1) ∧ profile 130 4=(1,6,0)
    ∧ profile 170 8=(7,4,8) ∧ (slice 0 2).length=0 := by native_decide

def normAt (v : Table) (m : Nat) : List Int := Id.run do
  let mut res : Array Int := #[]
  for n in List.range 11 do
    let low := (List.range n).foldl (fun a j => a+res[j]!*atDegree v (n-j) 0) (0:Int)
    res := res.push (atDegree v n m-low)
  return res.toList
theorem physical_obs : let w := layer (layer emptyWeight)
    normAt w 34=[0,0,0,0,2,0,8,0,36,0,90] ∧
    normAt w 130=[0,0,0,0,1,0,9,0,68,0,111] ∧
    normAt w 170=[0,0,0,0,0,0,0,0,7,0,50] := by native_decide
theorem gap_matched (a : ℝ) (h : a+2-6=8-9) :
    a=3 ∧ 8-(a+2)=3 ∧ (50-(8*a+4))=22 := by
  constructor
  · linarith
  constructor <;> linarith
end Wheel32
