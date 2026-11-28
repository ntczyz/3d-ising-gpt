import Data78
namespace Galois78
open Certificate77 Spectrum77

def product (p : Nat) (fs : Array Factor) :=
  fs.foldl (fun a h => conv p (a.size+h.f.size-1) a h.f) #[1]

def liftPair (p : Nat) (fs : Array Factor) : V := Id.run do
  let g := product p fs
  let t := 5*23^(p-2)%p
  let a := t^12*(1+p-t*t%p)^17%p
  let mut f := #[g[288]!]
  for j in [1:289] do
    f := conv p (f.size+2) f #[a,0,1]
    f := f.set! j ((f[j]!+g[288-j]!)%p)
  return f

theorem earlier :
    liftPair 1013 Data78.fs1013 = product 1013 Certificate77.fs1013 ∧
    liftPair 1021 Data78.fs1021 = product 1021 Certificate77.fs1021 := by native_decide

theorem fresh : Physical77.checkPhysical 1033
    #[⟨liftPair 1033 Data78.fs1033,#[],#[]⟩] Data78.bez1033 = true := by native_decide

def check (p : Nat) (fs : Array Factor) := fs.all (fun h =>
  if h.f.size==2 then h.f[1]! == 1 else rabin p h)

theorem certificates :
    check 1013 Data78.fs1013 && check 1021 Data78.fs1021 && check 1033 Data78.fs1033 = true := by
  native_decide
theorem distinct_factors :
    (Data78.fs1013.map Factor.f).toList.Nodup ∧ (Data78.fs1033.map Factor.f).toList.Nodup := by
  native_decide
theorem cycle_types :
    degrees Data78.fs1013 = [2,39,247] ∧ degrees Data78.fs1021 = [7,8,9,264] ∧
    degrees Data78.fs1033 = [1,1,1,3,4,6,8,40,45,179] := by native_decide
theorem cycle_arithmetic : Nat.Prime 1033 ∧ Nat.Prime 179 ∧ 144 < 179 ∧ 179+3 ≤ 288 ∧
    360%179 ≠ 0 ∧ ([1,1,1,3,4,6,8,40,45] : List Nat).all (fun n => 360%n==0) = true ∧
    (288-3)%2=1 := by native_decide
end Galois78
