import LadderBands34
namespace Feedback35
-- Signed horizontal subgraphs, indexed by edge count and odd-endpoint mask.
def tab {α : Type} (n : Nat) (f : Nat → α) := Array.ofFn (fun i : Fin n => f i.val)
def edges (w : Nat) : List Nat :=
  ((List.range w).map (fun i => 3*2^(2*i))) ++
  ((List.range (2*w-2)).map (fun i => 5*2^i))
def tables (w : Nat) : Array (Array Int) := Id.run do
  let n := 4^w
  let mut h := tab (w+3) fun d => tab n fun i => (if d=0 ∧ i=0 then 1 else 0 : Int)
  for e in edges w do
    let old := h
    h := tab (w+3) fun d => if d=0 then old[0]! else
      tab n fun i => (old[d]!)[i]! - (old[d-1]!)[i ^^^ e]!
  return h

def feedback (w : Nat) : Array Int := Id.run do
  let es := edges w
  let h := tables w
  let n := 4^w
  let sizes := tab n fun s => ((List.range (2*w)).filter fun i => s.testBit i).length
  let m := tab n fun s => (h[sizes[s]! / 2]!)[s]!
  let pairMask := es.enum.bind fun (i,e) => (es.drop (i+1)).map fun f => e ^^^ f
  let a := tab n fun s =>
    let k := sizes[s]!
    (h[k/2+1]!)[s]! + ((es.filterMap fun e =>
      if sizes[s ^^^ e]! = k then some m[s ^^^ e]! else none).sum)
  let mut result := Array.mkArray (w+1) (0:Int)
  for s in List.range n do
    let k := sizes[s]!
    if k>0 && k%2==0 then
      let lo := es.map (s ^^^ ·) |>.filter fun r => sizes[r]! + 2=k
      let up := es.map (s ^^^ ·) |>.filter fun r => sizes[r]! = k+2
      let eqs := es.map (s ^^^ ·) |>.filter fun r => sizes[r]! = k
      let c := (h[k/2+2]!)[s]! - (lo.map (fun r => m[r]!)).sum+(up.map (fun r => m[r]!)).sum
      let r1 := (eqs.map (fun r => a[r]!)).sum
      let same := (pairMask.map (s ^^^ ·) |>.filter fun r => sizes[r]! = k).map (fun r => m[r]!)
      let excursion := up.bind fun u =>
        (es.map (u ^^^ ·) |>.filter fun r => sizes[r]! = k).map fun r => m[r]!
      let b := c+r1-same.sum+excursion.sum
      result := result.modify (k/2) (·+a[s]! ^ 2+2*m[s]! * b)
  return result
def rows : Array (Array Int) :=
 #[#[0],#[0,2],#[0,24,16],#[0,48,116,60],#[0,72,356,532,220],
   #[0,96,740,1970,2076,720],#[0,120,1268,5016,9156,7636,2288],
   #[0,144,1940,10318,27516,38524,26608,7014]]
theorem calculated : (tab 8 feedback)=rows := by native_decide
def total (w : Nat) := (rows[w]!).toList.sum
def det3 (a b c d e f g h i : Int) := a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
def hankel4 (w : Nat) :=
 let a:=total w; let b:=total (w+1); let c:=total (w+2); let d:=total (w+3)
 let e:=total (w+4); let f:=total (w+5); let g:=total (w+6)
 a*det3 c d e d e f e f g-b*det3 b d e c e f d f g+
 c*det3 b c e c d f d e g-d*det3 b c d c d e d e f
theorem hankel : hankel4 1=86600048 := by native_decide
-- A normalized row u(t)=b(t) H(t)^(-1) mod t³, written without an inverse.
theorem jet_quotient {R : Type*} [Ring R] (u₀ n₁ n₂ h₁ h₂ : R) :
 let u₁:=n₁-u₀*h₁
 let u₂:=n₂-u₁*h₁-u₀*h₂
 u₁+u₀*h₁=n₁ ∧ u₂+u₁*h₁+u₀*h₂=n₂ := by dsimp; constructor <;> abel
theorem square_jet (a b c : ℝ) :
 (a+b+c)^2 = a^2+2*a*b+(b^2+2*a*c)+2*b*c+c^2 := by ring
-- D(z,x) and numerator N(z,x), with z indexed outside and x inside.
def den : List (Nat × Nat × Int) :=
 [(0,0,1),(1,0,-1),(1,1,-2),(2,1,-1),(2,2,-2),(3,3,1)]
def num : List (Nat × Nat × Int) :=
 [(1,1,2),(2,1,20),(2,2,8),(3,1,2),(3,2,-8),(3,3,-4),(4,3,-4)]
def cert (w j : Nat) :=
 let left := (den.bind fun (u,v,a) => den.map fun (s,r,b) =>
   if u+s≤w ∧ v+r≤j then a*b*((rows[w-u-s]!).getD (j-v-r) 0) else 0).sum
 let right := (num.map fun (u,v,a) => if u=w ∧ v=j then a else 0).sum
 left=right
instance (w j : Nat) : Decidable (cert w j) := by unfold cert; infer_instance
theorem candidate_prefix : ∀ w : Fin 8, ∀ j : Fin 15, cert w j := by native_decide
end Feedback35





