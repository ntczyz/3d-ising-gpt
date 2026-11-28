import Grade43
namespace Rates43
open Density43
def upperSlopes : List Nat := [8455,8517,8580,8643,8707,8770,8833,8897,8961,9024,9088,9152,9216,9281,9345,9409,9474,9539,9604,9668,9733,9799,9864]
def lowerSlopes : List Nat := [1073,1086,1099,1112,1125,1138,1152,1165,1179,1192,1206,1220,1233,1247,1262,1276,1290,1304,1319,1334,1348,1363,1378,1393,1408,1423,1439,1454]
def upperOK : Bool := (List.range 23).all fun i =>
  let k := 219+i
  let b := k+1
  let (s,d) := count 219 b true
  let z := s+d
  -- Upper envelope (b/1000)*(corr - k/1000)/(1-(b/1000)^2)
  decide (1000*s ≥ 1000*d+k*z ∧
    100000*b*(1000*s-1000*d-k*z) ≤ upperSlopes[i]!*(1000000-b*b)*z ∧ upperSlopes[i]! < 10000)
def lowerOK : Bool := (List.range 28).all fun i =>
  let k := 190+i
  let (s,d) := count 218 k false
  let z := s+d
  decide (1000*s ≥ 1000*d+(k+1)*z ∧
    100000*k*(1000*s-1000*d-(k+1)*z) ≥ lowerSlopes[i]!*(1000000-k*k)*z ∧ lowerSlopes[i]! > 1000)
def upperGain := (upperSlopes.map (fun h => 10000-h)).sum
def lowerGain := (lowerSlopes.map (fun l => l-1000)).sum
theorem certificates : upperOK=true ∧ lowerOK=true ∧ upperGain>80*242 ∧ lowerGain>33*218 := by native_decide
end Rates43
