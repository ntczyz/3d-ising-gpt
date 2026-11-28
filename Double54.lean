import Width34Galois
namespace Double54
open Pair32
open Width34Galois (product fastFrob invTest)
def bit (m i : Nat) := (m/2^i)%2
def pairCt (m i : Nat) := bit m (2+2*i)+bit m (3+2*i)
def pack (a b u v w : Nat) := (((a*2+b)*3+u)*3+v)*3+w
def key (m : Nat) :=
  let a := bit m 0
  let b := bit m 1
  let u := pairCt m 0
  let v := pairCt m 1
  let w := pairCt m 2
  min (pack a b u v w) (pack b a w v u)
def cut (m : Nat) :=
  2*dif 4 m 0-bit m 0*(pairCt m 0+pairCt m 1)-bit m 1*(pairCt m 1+pairCt m 2)
def states := idx 256
def reps := states.filter (fun m => (states.find? (fun s => key s == key m)) == some m)
def mat (p : Nat) : Mat := Id.run do
  let groups := reps.map (fun m => states.filter (fun s => key s==key m))
  return (reps.map (fun m => (groups.map (fun g => (g.foldl
    (fun z s => z+2^(32-2*cut m-dif 4 m s)) 0)%p)).toArray)).toArray
def traceCount (k : Nat) := (reps.filter (fun m =>
    key (m ^^^ 252)==key m && dif 4 m 0%2==k)).length
theorem symmetries : reps.length=63 ∧ traceCount 1=traceCount 0+3 ∧
    states.all (fun m => cut m+cut (m ^^^ 252)==12) = true := by native_decide
def possible (ds : List Nat) := ds.foldl (fun (u : List Nat) d => u++u.map (·+d)) [0]
theorem no_split : ((possible [1,1,29,29]).filter
    (fun i => (possible [6,6,13,13,22]).contains i)).eraseDups = [0,60] := by native_decide
def f23_0 : Vec := #[5]
def f23_1 : Vec := #[14]
def f23_2 : Vec := #[21,13,13,21,11,8,6,5,6,3,13,22,13,12,3,19,12,14,14,18,1,22,0,18,13,21,22,9,2]
theorem certf23_2 : fastFrob 23 f23_2 29=var 29 ∧ invTest 23 f23_2 1 #[11,18,18,12,1,6,2,12,13,7,20,3,17,14,19,14,11,22,6,18,1,11,0,6,2,20,12,16,3]=true := by native_decide
def f23_3 : Vec := #[11,22,7,12,1,5,14,0,12,11,14,16,16,17,2,10,17,5,12,5,10,20,9,20,19,6,1,5,5]
theorem certf23_3 : fastFrob 23 f23_3 29=var 29 ∧ invTest 23 f23_3 1 #[10,12,16,22,14,3,2,11,15,0,7,20,5,0,19,8,3,17,2,19,13,3,4,2,9,22,10,5,15]=true := by native_decide
theorem fromSpins23 : charpoly (mat 23) 23 = product 23 [f23_0,f23_1,f23_2,f23_3,#[22],#[22],#[22]] := by native_decide
def f29_0 : Vec := #[19,10,19,27,8,2]
theorem certf29_0 : fastFrob 29 f29_0 6=var 6 ∧ invTest 29 f29_0 3 #[9,9,11,2,10,14]=true ∧ invTest 29 f29_0 2 #[19,23,1,6,18,5]=true := by native_decide
def f29_1 : Vec := #[18,16,22,4,25,5]
theorem certf29_1 : fastFrob 29 f29_1 6=var 6 ∧ invTest 29 f29_1 3 #[22,23,12,27,26,6]=true ∧ invTest 29 f29_1 2 #[13,8,17,19,22,8]=true := by native_decide
def f29_2 : Vec := #[10,17,14,25,6,25,16,22,26,23,25,23,2]
theorem certf29_2 : fastFrob 29 f29_2 13=var 13 ∧ invTest 29 f29_2 1 #[14,23,16,15,11,20,21,18,1,26,19,19,5]=true := by native_decide
def f29_3 : Vec := #[11,13,2,21,14,16,8,2,3,27,21,6,6]
theorem certf29_3 : fastFrob 29 f29_3 13=var 13 ∧ invTest 29 f29_3 1 #[8,9,10,21,27,14,28,3,19,16,27,27,23]=true := by native_decide
def f29_4 : Vec := #[16,28,6,8,5,11,13,17,5,22,7,22,16,9,22,21,6,3,5,10,13,13]
theorem certf29_4 : fastFrob 29 f29_4 22=var 22 ∧ invTest 29 f29_4 11 #[11,11,23,3,22,2,0,11,16,25,19,25,9,8,2,15,15,10,5,1,2,7]=true ∧ invTest 29 f29_4 2 #[6,12,9,26,26,11,13,7,28,1,2,26,24,14,19,26,8,14,10,1,6,28]=true := by native_decide
theorem fromSpins29 : charpoly (mat 29) 29 = product 29 [f29_0,f29_1,f29_2,f29_3,f29_4,#[13],#[13],#[13]] := by native_decide
end Double54
namespace Double54
open Pair32
open Width34Galois (product fastFrob invTest)
-- Convert the paired, descending coefficient list into the scaled ordinary spectrum.
def liftPair (p : Nat) (fs : List Vec) : Vec := Id.run do
  let g := ((product p fs).toList.reverse).toArray
  let mut a := tab 61 (fun _ => 0)
  for k in idx 31 do
    for j in idx (k+1) do
      let i := 30+k-2*j
      a := a.set! i ((a[i]!+g[k]!*Nat.choose k j*(110075314176%p)^j)%p)
  for _ in idx 3 do
    a := tab (a.size+1) (fun i => ((if i=0 then 0 else a[i-1]!) +
          neg p (331776*(a[i]?.getD 0)))%p)
  return a.toList.reverse.toArray
def g7_0 : Vec := #[4]
def g7_1 : Vec := #[1,4]
theorem certg7_1 : fastFrob 7 g7_1 2=var 2 ∧ invTest 7 g7_1 1 #[2,1]=true := by native_decide
def g7_2 : Vec := #[3,5,0,3,1,0,4,0,0,6,4,1,4,2,5,2,6,0,4,6,5,3,0,5,6,5,2]
theorem certg7_2 : fastFrob 7 g7_2 27=var 27 ∧ invTest 7 g7_2 9 #[2,1,1,5,6,3,4,6,1,6,2,1,2,2,0,0,4,2,1,1,3,6,5,1,5,2,6]=true := by native_decide
theorem pairedSpins7 : charpoly (mat 7) 7 = liftPair 7 [g7_0,g7_1,g7_2] := by native_decide
def g23_0 : Vec := #[19]
def g23_1 : Vec := #[13,7,5,20,10,16,7,4,22,13,21,22,22,5,0,18,10,17,17,2,2,13,7,0,0,5,20,18,7]
theorem certg23_1 : fastFrob 23 g23_1 29=var 29 ∧ invTest 23 g23_1 1 #[13,22,11,13,19,6,13,20,9,21,8,20,19,4,5,5,18,6,14,8,7,6,10,12,15,15,14,4,5]=true := by native_decide
theorem pairedSpins23 : charpoly (mat 23) 23 = liftPair 23 [g23_0,g23_1] := by native_decide
end Double54
