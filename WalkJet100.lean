import Mathlib.Tactic.Ring
namespace WalkJet100
abbrev Pt := Int × Int
def moves : List Pt := [(1,0),(-1,0),(0,1),(0,-1)]
def ends (avoid : Bool) : Nat → Pt → List Pt → List Pt
  | 0, pos, _ => [pos]
  | n+1, pos, seen => moves.bind (fun m =>
      let p := (pos.1+m.1,pos.2+m.2)
      if avoid && seen.contains p then [] else ends avoid n p (p::seen))
def table (avoid : Bool) (n : Nat) := ends avoid n (0,0) [(0,0)]

-- Equality as multisets, hence equal Laurent polynomials in both directions.
theorem individual_displacements :
    List.Perm (table false 2) (table true 2 ++ List.replicate 4 (0,0)) ∧
    List.Perm (table false 3) (table true 3 ++
      (List.replicate 7 moves).join) := by native_decide

-- Taylor coefficients for the logarithm and exponential of the walk symbol.
theorem log_coeffs (e : ℚ) :
    (e^2-4)-e^2/2=e^2/2-4 ∧
    (e^3-7*e)-e*(e^2-4)+e^3/3=e^3/3-3*e := by constructor <;> ring

theorem unit_distance_scale (e : ℚ) :
    (e^2/2-4)+(e^3/3-3*e)+(e+e^2/2-4)^2/2 =
    4-7*e-e^2+5*e^3/6+e^4/8 := by ring
end WalkJet100
