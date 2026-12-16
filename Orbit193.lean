import OctetCheck193
/-! Signed axis permutations and even translations of the sixteen sets of
midpoints. All finite reductions here use the kernel. -/
namespace Orbit193
open OctetCheck193
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

def pack (x y z : Nat) := x%8+8*(y%8)+64*(z%8)
def translate (i o : Nat) := pack (i%8+8-o%8/2*2)
    (i/8%8+8-o/8%8/2*2) (i/64+8-o/64/2*2)
def canon (s : List Nat) := s.foldl (fun m o =>
   min m (mask (s.map (fun v => translate v o)))) (1 <<< 512)

def orders : List (Nat × Nat × Nat) :=
   [(1,8,64),(1,64,8),(8,1,64),(8,64,1),(64,1,8),(64,8,1)]
def image (p : Nat × Nat × Nat) (b i : Nat) :=
    pack ((1+6*(b%2))*(i/p.1%8))
      ((1+6*(b/2%2))*(i/p.2.1%8)) ((1+6*(b/4%2))*(i/p.2.2%8))
def orbit (s : List Nat) : List Nat :=
  (orders.bind (fun p => (List.range 8).map (fun b =>
     canon (s.map (image p b))))).eraseDups
def sig (s : List Nat) := (orbit s).foldl min (1 <<< 512)
def direction (i : Nat) := if i%2=1 then 1 else if i/8%2=1 then 8 else 64
def coarse (i : Nat) := (i%8/2)+4*(i/8%8/2)+16*(i/64/2)
def ends (i : Nat) := [coarse (inc (direction i) i 1),coarse (inc (direction i) i 7)]
def jump4 (v a : Nat) := v-a*(v/a%4)+a*((v/a+1)%4)
def down4 (v a : Nat) := v-a*(v/a%4)+a*((v/a+3)%4)
def adj (v : Nat) := mask ([1,4,16].bind (fun a => [jump4 v a,down4 v a]))
def ok (s : List Nat) :=
   s.length==6 && s.eraseDups.length==6 &&
   (s.all fun i => i%2+i/8%2+i/64%2==1) &&
   ([1,8,64].all fun d => let k := (s.map direction).count d; k%2==0 && decide (k≤4)) &&
   (s.bind ends).foldl (fun m i => m ^^^ adj i) 0 == 0

theorem valid : marks.all ok=true := by decide

theorem sizes : marks.map (fun s => (orbit s).length) =
    [12,6,6,1,3,12,3,12,1,6,6,12,24,4,8,12] := by decide

theorem different : (marks.map sig).eraseDups.length=16 := by decide

def testfree (s : List Nat) :=
  let h := s.head!
  (s.filter (fun v => direction v == direction h &&
   mask (s.map (fun i => translate i v)) == mask (s.map (fun i => translate i h)))).length
theorem no_stabilizer : (marks.map testfree).all (· == 1) = true := by decide

#print axioms valid
#print axioms sizes
#print axioms different
#print axioms no_stabilizer
end Orbit193
