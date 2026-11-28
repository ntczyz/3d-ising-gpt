import Tube30
namespace Hankel30
def indices := List.range 64
def kernel := (indices.map fun y => (indices.map fun x =>
  51^(RG29Seam.mismatches x y)%101).toArray).toArray
def step (M : Array (Array Nat)) (v : Array Nat) := (indices.map fun y =>
  (indices.foldl (fun s x => s+M[y]![x]!*v[x]!) 0)%101).toArray
def finish (v : Array Nat) := (indices.foldl (fun s x =>
  s+v[x]!*(51^(RG29Seam.mismatches x x)%101)) 0)%101
def values (M : Array (Array Nat)) : Nat → Array Nat → List Nat
  | 0,_ => []
  | n+1,v => finish v :: values M n (step M v)
def sequence := (values kernel 27 (Array.mkArray 64 1)).toArray
def inverse : Array (Array Nat) := #[#[85,84,39,23,90,48,49,2,99,22,62,7,66,26],#[84,55,13,54,42,89,79,92,33,56,50,21,10,9],#[39,13,95,52,59,18,65,97,72,53,34,26,58,4],#[23,54,52,44,90,89,87,31,59,98,15,56,27,6],#[90,42,59,90,34,73,31,33,93,12,63,57,32,99],#[48,89,18,89,73,91,36,18,14,38,57,30,38,28],#[49,79,65,87,31,36,61,40,0,29,56,39,39,38],#[2,92,97,31,33,18,40,50,93,54,10,59,89,66],#[99,33,72,59,93,14,0,93,3,39,77,60,77,38],#[22,56,53,98,12,38,29,54,39,3,7,32,94,19],#[62,50,34,15,63,57,56,10,77,7,38,27,92,41],#[7,21,26,56,57,30,39,59,60,32,27,39,91,35],#[66,10,58,27,32,38,39,89,77,94,92,91,71,5],#[26,9,4,6,99,28,38,66,38,19,41,35,5,0]]
def check := Id.run do
  let s := sequence
  let inv := inverse
  for i in List.range 14 do
    for j in List.range 14 do
      let v := (List.range 14).foldl (fun a k => a+s[i+k]!*inv[k]![j]!) 0
      if v%101 != (if i=j then 1 else 0) then return false
  return true
theorem physical_hankel_inverse : check=true := by native_decide
end Hankel30
