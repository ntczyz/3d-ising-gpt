import Line44
namespace LineCheck44
def h : Rat := (25/39 : Rat)^2
def bcoeff : Nat → Rat
  | 0 => 1
  | n+1 => -(1-h)*h^(n+1)*bcoeff n/(1-h^(n+1))^2
def value (z : Rat) (n : Nat) :=
  (List.range (n+1)).foldl (fun (a : Rat) (j : Nat) => a+bcoeff j*z^j) 0
def lo : Rat := 19159877/10000000
def hi : Rat := 19159878/10000000
theorem bracket : 0<value lo 11 ∧ value hi 10<0 ∧
    2*hi*(1-h)*h^2/(1-h^2)^2<1 := by native_decide
end LineCheck44
