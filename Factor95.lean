import Quartet95
namespace Factor95

def half : List ℤ := [1,-32,15024,35744,413536248,-36345489312,4065097455632,
  -141995467051488,3761463936191004,-66013379196380064,764539009508343728,
  -6006554607337420000,32947340929493305288,-127639792189425284896,
  351085112644722912656,-675541037628493382240]
def coeff := half ++ [867352307519895977030] ++ half.reverse
def q := ((coeff.take 32).map (fun z => (z%761).toNat)).toArray
abbrev V := Array Nat
def vec (f : Nat → Nat) : V := ((List.range 32).map f).toArray
def X := vec (fun i => if i==1 then 1 else 0)
def one := vec (fun i => if i==0 then 1 else 0)
-- Multiplication by X in F_761[X]/Q, followed by Horner multiplication.
def next (a : V) : V := vec fun i =>
  ((if i==0 then 0 else a[i-1]!) + (761-a[31]!)*q[i]!)%761
def mul (a b : V) : V := b.toList.reverse.foldl (fun s k =>
  let t := next s
  vec (fun i => (t[i]!+k*a[i]!)%761)) (vec (fun _ => 0))
def frob (a : V) : V :=
  (List.range 10).reverse.foldl (fun s j =>
    let t := mul s s
    if (761:Nat).testBit j then mul t a else t) one
def mid := (List.range 16).foldl (fun s _ => frob s) X
def inverse : V := #[366,437,299,551,495,52,441,57,92,603,586,179,483,519,
  502,513,747,105,412,690,209,49,694,214,502,40,368,630,579,164,260,28]
theorem rabin_checks :
    Nat.Prime 761 ∧ (39^2+1)%761=0 ∧ coeff.length=33 ∧ coeff.reverse=coeff ∧ coeff.sum=(2:ℤ)^64 ∧
    (List.range 16).foldl (fun s _ => frob s) mid=X ∧
    mul (vec (fun i => (mid[i]!+761-X[i]!)%761)) inverse=one := by native_decide
end Factor95
