import Six41
namespace AllOrders41
open Six41

def hnegative (linear constant sr pr : Rat) : Bool :=
  decide (constant^2+constant*linear*sr+linear^2*pr<0 ∨ 2*constant+linear*sr<0)

def ruled (v : Array Nat) (o : List Nat) : Bool := Id.run do
  let m := fun (s : List Nat) => (v[(s.map fun i => 2^o[i]!).sum]! : Rat)/v[0]!
  let a : PairFn := fun i j => m [i,j]
  let b := dual (fun s => m s - pf a s)
  let h := pf b sites
  let r := m sites-pf a sites-(sites.map fun i =>
    ((sites.filter (fun j => i<j)).map fun j => a i j*b i j).sum).sum
  if h<0 then return true
  if h=0 then return decide (r≠0)
  let sr := r/h
  let pr := -1/h
  let d := dual (pf b)
  let av := (Array.range 36).map fun k => a (k/6) (k%6)
  let dv := (Array.range 36).map fun k => d (k/6) (k%6)
  let A := fun i j => av[6*i+j]!
  let D := fun i j => dv[6*i+j]!
  if sites.any (fun i => sites.any (fun j => i<j && hnegative (D i j) (A i j) sr pr)) then return true
  return (List.range 64).any fun mask =>
    match subset mask with
    | [i,j,k,l] => [(i,j,k,l),(i,l,j,k)].any fun (x,y,z,w) =>
        let c0 := A x y*A z w-A i k*A j l
        let c1 := A x y*D z w+D x y*A z w-A i k*D j l-D i k*A j l
        let c2 := D x y*D z w-D i k*D j l
        hnegative (c1+c2*sr) (c0-c2*pr) sr pr
    | _ => false

def checkAll (p q : Nat) : Bool := Id.run do
  let v := raw p q
  let orders := ([1,2,5,4,3] : List Nat).permutations.filter (fun xs => xs[0]!<xs[4]!)
  return orders.length==60 && orders.all fun xs => ruled v (0::xs)
theorem near_all : checkAll 7 32 = true := by native_decide
theorem warm_all : checkAll 1 2 = true := by native_decide
end AllOrders41
