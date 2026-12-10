import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace SquarePair136

/- Four sites in cyclic order. A source or a configuration uses one bit
per site. The physical graph has one copy of each of its four edges. -/
def ports : List ℕ := [3, 6, 12, 9, 5, 10]
def edges : List (ℕ × ℕ) := [(0,1),(1,2),(2,3),(3,0)]
def spin (s i : ℕ) : ℤ := if s.testBit i then -1 else 1
def obs (s p : ℕ) : ℤ :=
  ((List.range 4).map (fun i => if p.testBit i then spin s i else 1)).prod
def walls (s : ℕ) : ℕ :=
  (edges.filter (fun e => spin s e.1 != spin s e.2)).length
def counts (p n : ℕ) : ℤ :=
  ((List.range 16).map (fun s => if walls s = n then obs s p else 0)).sum
def hist (p : ℕ) := (List.range 5).map (counts p)

theorem spin_histograms :
    ([0,3,6,12,9,5,10,15] : List ℕ).map hist =
    [[2,0,12,0,2],[2,0,0,0,-2],[2,0,0,0,-2],
     [2,0,0,0,-2],[2,0,0,0,-2],[2,0,-4,0,2],
     [2,0,-4,0,2],[2,0,-4,0,2]] := by decide

theorem spin_product :
    (List.range 16).all (fun s => ports.all (fun p =>
      ports.all (fun q => obs s p * obs s q == obs s (Nat.xor p q)))) = true := by decide

theorem histogram_weights (t : ℝ) :
    2*(1+t)^4+12*(1+t)^2*(1-t)^2+2*(1-t)^4 = 16*(1+t^4) ∧
    2*(1+t)^4-2*(1-t)^4 = 16*(t+t^3) ∧
    2*(1+t)^4-4*(1+t)^2*(1-t)^2+2*(1-t)^4 = 16*(2*t^2) := by
  exact ⟨by ring,by ring,by ring⟩

theorem square_law (t : ℝ) (hn : 1+t^4≠0) :
    2*((t+t^3)/(1+t^4))^2 = (2*t^2/(1+t^4))*(1+2*t^2/(1+t^4)) := by
  field_simp
  ring

def near : ℕ → Bool
  | 3 | 6 | 12 | 9 => true
  | _ => false
def liftPair (x y : ℝ) (p : ℕ) := if near p then x else y
def moment (a b : ℝ) (p : ℕ) := if p=0 then 1 else liftPair a b p
def applyG (a b : ℝ) (f : ℕ → ℝ) (p : ℕ) : ℝ :=
  (ports.map (fun q => (moment a b (Nat.xor p q) - moment a b p * moment a b q)*f q)).sum
def h (b : ℝ) := (1-b)*(1+2*b)
def e (a b : ℝ) := 2*a*(1-b)

theorem physical_step (a b x y : ℝ) (law : 2*a^2=b*(1+b))
    (p : ℕ) (hp : p ∈ ports) :
    applyG a b (liftPair x y) p =
      liftPair (h b*x+e a b*y) (2*e a b*x+h b*y) p := by
  simp only [ports,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp (config := {decide := true}) [applyG,ports,near,liftPair,moment,h,e]
    first | (solve | ring) | linear_combination -2*x*law

/- A power of the reduced matrix has rows (A,B) and (2B,A). -/
def powPair (h₀ e₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1,0)
  | n+1 => let z := powPair h₀ e₀ n
           (h₀*z.1+2*e₀*z.2, e₀*z.1+h₀*z.2)

def startAfter (a b : ℝ) (n : ℕ) : ℕ → ℝ :=
  let z := powPair (h b) (e a b) n
  liftPair (z.1*a+z.2*b) (2*z.2*a+z.1*b)

def iterateG (a b : ℝ) : ℕ → ℕ → ℝ
  | 0 => liftPair a b
  | n+1 => applyG a b (iterateG a b n)

theorem physical_power (a b : ℝ) (law : 2*a^2=b*(1+b))
    (n p : ℕ) (hp : p ∈ ports) :
    iterateG a b n p = startAfter a b n p := by
  induction n generalizing p with
  | zero => simp [iterateG,startAfter,powPair]
  | succ n ih =>
    have sub : applyG a b (iterateG a b n) p = applyG a b (startAfter a b n) p := by
      unfold applyG
      congr 1
      apply List.map_congr
      intro q hq
      rw [ih q hq]
    rw [iterateG,sub]
    unfold startAfter
    rw [physical_step _ _ _ _ law p hp]
    simp only [powPair]
    congr 1 <;> ring

def gain (a b : ℝ) (n : ℕ) :=
  (ports.map (fun p => liftPair a b p * iterateG a b n p)).sum

theorem gain_expansion (a b : ℝ) (law : 2*a^2=b*(1+b)) (n : ℕ) :
    gain a b n =
    let z := powPair (h b) (e a b) n
    (4*a^2+2*b^2)*z.1+8*a*b*z.2 := by
  unfold gain
  have sub : (ports.map (fun p => liftPair a b p * iterateG a b n p)) =
      ports.map (fun p => liftPair a b p * startAfter a b n p) := by
    apply List.map_congr
    intro q hq
    rw [physical_power _ _ law n q hq]
  rw [sub]
  simp [ports,liftPair,near,startAfter]
  ring

/-- cᵀGⁿc is proportional to the trace at n+1; valid without division. -/
theorem endpoint_to_trace (a b : ℝ) (law : 2*a^2=b*(1+b)) (n : ℕ) :
    (1-b)*gain a b n = 2*b*(powPair (h b) (e a b) (n+1)).1 := by
  rw [gain_expansion _ _ law]
  simp only [powPair,h,e]
  linear_combination 2*(1-b)*(powPair ((1-b)*(1+2*b)) (2*a*(1-b)) n).1*law

theorem determinant_square (a b : ℝ) (law : 2*a^2=b*(1+b)) :
    (h b)^2-2*(e a b)^2=(1-b)^2 := by
  unfold h e
  linear_combination -4*(1-b)^2*law

theorem krylov_det (a b : ℝ) (law : 2*a^2=b*(1+b)) :
    a*(2*e a b*a+h b*b)-b*(h b*a+e a b*b)=e a b*b := by
  linear_combination e a b*law

theorem gain_recurrence (a b : ℝ) (law : 2*a^2=b*(1+b)) (n : ℕ) :
    gain a b (n+2)=2*h b*gain a b (n+1)-(1-b)^2*gain a b n := by
  simp only [gain_expansion _ _ law,←determinant_square _ _ law,powPair]
  ring

theorem no_common_root (b u : ℝ) (hit : (1-b)*u=1+2*b) :
    1-2*h b*u+(1-b)^2*u^2 = -4*b*(1+b) := by
  calc
    _ = 1-(1+2*b)^2+((1-b)*u-(1+2*b))^2 := by unfold h; ring
    _ = _ := by rw [hit]; ring

theorem resolvent_components (a b u : ℝ) (law : 2*a^2=b*(1+b)) :
    let H := h b
    let E := e a b
    let D := 1-2*H*u+(1-b)^2*u^2
    (1-u*H)*((1-u*H)*a+u*E*b)-u*E*(2*u*E*a+(1-u*H)*b)=D*a ∧
    -2*u*E*((1-u*H)*a+u*E*b)+(1-u*H)*(2*u*E*a+(1-u*H)*b)=D*b ∧
    u*(4*a*((1-u*H)*a+u*E*b)+2*b*(2*u*E*a+(1-u*H)*b)) =
      2*b*u*((1+2*b)-(1-b)*u) := by
  dsimp only
  constructor
  · linear_combination u^2*a*determinant_square a b law
  constructor
  · linear_combination u^2*b*determinant_square a b law
  · unfold h e
    linear_combination (2*u+u^2*(-2+6*b-4*b^2))*law

open PowerSeries
noncomputable def series (a b : ℝ) : PowerSeries ℝ := PowerSeries.mk (gain a b)

/-- The coefficient at uⁿ in this series has n+1 active cuts. The
ordinary generating function counted by cuts is u times this series. -/
theorem generating_function (a b : ℝ) (law : 2*a^2=b*(1+b)) :
    (1-C ℝ (2*h b)*X+C ℝ ((1-b)^2)*X^2)*series a b =
    C ℝ (2*b*(1+2*b))-C ℝ (2*b*(1-b))*X := by
  have first : gain a b 0=2*b*(1+2*b) := by
    rw [gain_expansion _ _ law]
    simp only [powPair]
    linear_combination 2*law
  have second : gain a b 1-2*h b*gain a b 0 = -(2*b*(1-b)) := by
    simp only [gain_expansion _ _ law,powPair,h,e]
    linear_combination (1-b)*(-2+4*b)*law
  have expand : (1-C ℝ (2*h b)*X+C ℝ ((1-b)^2)*X^2)*series a b =
      series a b - C ℝ (2*h b)*(X*series a b) +
      C ℝ ((1-b)^2)*(X*(X*series a b)) := by ring
  rw [expand]
  ext n
  cases n with
  | zero =>
    simpa only [map_add,map_sub,coeff_C_mul,coeff_zero_X_mul,coeff_C,coeff_X,
      if_pos rfl,if_neg Nat.zero_ne_one,ite_true,ite_false,mul_zero,sub_zero,add_zero,series,coeff_mk]
      using first
  | succ n =>
    cases n with
    | zero =>
      simpa only [map_add,map_sub,coeff_C_mul,coeff_succ_X_mul,coeff_zero_X_mul,
        coeff_C,coeff_X,Nat.zero_add,if_pos rfl,if_neg Nat.one_ne_zero,
        ite_true,ite_false,mul_zero,add_zero,mul_one,
        zero_sub,series,coeff_mk] using second
    | succ n =>
      have notOne : n+1+1≠1 := by omega
      simpa only [map_add,map_sub,coeff_C_mul,coeff_succ_X_mul,coeff_C,coeff_X,
        if_neg (Nat.succ_ne_zero _),if_neg notOne,mul_zero,sub_zero,series,coeff_mk] using
        (show gain a b (n+2)-2*h b*gain a b (n+1)+(1-b)^2*gain a b n=0 by
          rw [gain_recurrence _ _ law]; ring)

#print axioms spin_histograms
#print axioms physical_power
#print axioms endpoint_to_trace
#print axioms krylov_det
#print axioms resolvent_components
#print axioms generating_function
end SquarePair136
