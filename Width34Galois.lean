import Width34
set_option maxRecDepth 6000
namespace Width34Galois
open Pair32 Width34
def f71 : Vec := #[55,32,17,4,18,24,2,22,74,70,59,37,61,26,20,40,47,24,5,29,25,5,88,60,21,75,15,89,36,51,57,73,68,90,81,4,71,7,50,77,42,49,41,34,73,35,77,18,80,52,15,45,15,83,88,63,65,53,12,24,90,91,41,40,41,47,38,36,67,1,16]
def f1 : Vec := #[61]
def f2 : Vec := #[25,31]
def f21 : Vec := #[72,53,56,5,91,42,60,98,0,21,17,77,54,6,50,52,40,95,68,57,12]
def inv21_7 : Vec := #[29,35,60,64,41,81,77,91,4,21,52,55,87,64,31,2,12,28,22,97,47]
def inv21_3 : Vec := #[30,70,95,65,93,50,40,2,47,10,93,89,97,43,0,44,83,92,80,10,55]
def f47 : Vec := #[58,58,13,4,41,97,81,53,89,41,63,98,31,21,29,17,1,92,13,58,48,81,22,34,80,53,36,5,70,98,16,15,52,93,97,3,84,51,10,66,16,81,16,60,85,50,59]
-- Both test fields split sqrt(q) and i; no choice affects the pair spectrum.
def a (p s i : Nat) := (if isEven i then 1 else p-1)*s^(p-1+13-2*hor 5 i)%p
def minus (p x y : Nat) := (x+neg p y)%p
def reduceRow (p : Nat) (v pos : Vec) (qr : List (List Nat)) (j : Nat) : Nat :=
  qr.foldl (fun total (row : List Nat) =>
    let val := v.get! (pos.get! (row.get! 3))
    if j=row.get! 0 then minus p total val else
    if j=row.get! 1 || j=row.get! 2 then (total+val)%p else total) (v.get! (pos.get! j))
def restrictBlock (p : Nat) (ext : Mat) (pos : Vec) (qr : List (List Nat)) (fs : List Nat) : Mat :=
  (fs.map fun i => (fs.map (reduceRow p (ext.get! (pos.get! i)) pos qr)).toArray).toArray
def B (p q s e : Nat) : Mat := Id.run do
  let ks : List Nat := keep

  let ky := keys
  let cl := ks.map (fun j => ((idx 1024).filter (fun x => ky[x]! == j),
                             (idx 1024).filter (fun x => ky[x]! == bar j)))
  let pw := tab 24 (fun d => q^d%p)
  let mm := fun i (xx : List Nat) => xx.foldl (fun b x => b+pw[sew x i]!) 0%p
  let ext : Mat := ((ks.map fun i =>
    ((ks.zip cl).map fun h =>
      let j := h.1
      let u := h.2.1
      let v := h.2.2
      let cj := neg p (e*a p s (bar j))
      let ri := neg p (e*a p s i)
      let z := bar i
      (mm i u+cj*mm i v+ri*mm z u+(cj*ri%p)*mm z v)%p).toArray)).toArray
  let pos : Vec := tab 1024 (fun r => ks.indexOf r)
  let qr : List (List Nat) := rows.take 5
  return restrictBlock p ext pos qr free
def product (p : Nat) (fs : List Vec) :=
  let times := fun (a b : Vec) => tab (a.size+b.size-1) (fun i => ((idx (i+1)).foldl
    (fun z j => z+(a[j]?.getD 0)*(b[i-j]?.getD 0)) 0)%p)
  ((fs.foldl (fun a f => times a (f.push 1)) #[1]).toList.reverse).toArray
theorem samples : 97∣(47*479-300) ∧ 101∣(4*479-300) ∧
  12^2%97=47 ∧ 22^2%97=96 ∧ 2^2%101=4 ∧ 10^2%101=100 := by decide
theorem mat97 : charpoly (B 97 47 12 22) 97 = product 97 [f71] := by native_decide
theorem mat101 : charpoly (B 101 4 2 10) 101 = product 101 [f1,f2,f21,f47] := by native_decide
def fastPow (p : Nat) (f a : Vec) :=
  ((idx 8).foldl (fun (v : Vec × Vec) i =>
     ((if p.testBit i then mul p f v.1 v.2 else v.1),mul p f v.2 v.2)) (one f.size,a)).1
def fastFrob (p : Nat) (f : Vec) (k : Nat) :=
  (idx k).foldl (fun a _ => fastPow p f a) (var f.size)
def noRoot (p : Nat) (f : Vec) := (idx p).all (fun x => f.toList.reverse.foldl
  (fun a c => (a*x+c)%p) 1 != 0)
def invTest (p : Nat) (f : Vec) (k : Nat) (b : Vec) :=
  let g := fastFrob p f k
  mul p f (tab f.size (fun i => minus p g[i]! (var f.size)[i]!)) b == one f.size
theorem cert71 : fastFrob 97 f71 71=var 71 ∧ noRoot 97 f71=true := by native_decide
theorem cert47 : fastFrob 101 f47 47=var 47 ∧ noRoot 101 f47=true := by native_decide
theorem cert2 : noRoot 101 f2=true := by native_decide
theorem cert21 : fastFrob 101 f21 21=var 21 ∧ invTest 101 f21 3 inv21_3=true ∧
    invTest 101 f21 7 inv21_7=true := by native_decide
end Width34Galois


