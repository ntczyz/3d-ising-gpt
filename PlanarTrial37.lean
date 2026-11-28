import MirrorTrial37
namespace PlanarTrial37
theorem change_bond (t a s : ℝ) (ss : s*s=1) :
 (1+t*s)*(1+a*s)^2=(1+2*t*a+a^2)+(t+2*a+t*a^2)*s := by
  linear_combination (2*t*a+a^2+t*a^2*s)*ss
def edges : List (Nat × Nat) := (List.range 12).bind fun i =>
  (if i%4<3 then [(i,i+1)] else [])++(if i<8 then [(i,i+4)] else [])
def matching := (List.range 6).map fun i => (2*i,2*i+1)
def diff (s : Nat) (e : Nat × Nat) := s.testBit e.1 != s.testBit e.2
def numerator (a b : Nat) := 3^12*((List.range 4096).map fun s =>
  let h:=(edges.filter (diff s)).length
  let d:=(matching.filter (diff s)).length
  2^(17-h)*(b+a)^(2*(6-d))*(b-a)^(2*d)).sum
def denominator (a b : Nat) := 2^(24+17)*(b^2+9*a^2)^6
theorem real_3x4 : numerator 47 968 * 844136675622139617626810431446754162376704000000 =
 denominator 47 968 * 1000046434388424289538333402149121011962591204777 := by native_decide
end PlanarTrial37
