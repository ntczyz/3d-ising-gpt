import Mathlib.Data.Nat.Bitwise
/-! Eight-point sources at L=4, one colour. Pick the preimage supported
on z=0,1. In a checkerboard layer of eight sites, number (x,y) by
2*x+y/2. Four-neighbour incidence is independent of the layer parity. -/
namespace Four193
set_option maxHeartbeats 14000000
set_option maxRecDepth 10000

def B (u : Nat) :=
  ((u*4%256)+(u/64)) ^^^ ((u/4)+(u%4)*64) ^^^
    ((u &&& 85)*3) ^^^ (((u/2) &&& 85)*3)
def wt (u : Nat) :=
  let pair := u-((u/2) &&& 85)
  let quad := (pair &&& 51)+((pair/4) &&& 51)
  quad%16+quad/16

def reps : List Nat := [0,1,3,5,7,15,18,19,22,23,29,30,31,51,55,63,90,91,95,123,127,255]
def y (i : Nat) := 2*(i%2)+(i/2)%2
def act (v a f : Nat) : Nat :=
  (List.range 8).foldl (fun c i =>
    if v.testBit i then
      let x₁ := if f%2==0 then i/2 else y i
      let y₁ := if f%2==0 then y i else i/2
      let x₂ := x₁*(1+2*(f/2%2))+a/2
      let y₂ := y₁*(1+2*(f/4%2))+y a
      c + (1 <<< (2*(x₂%4)+(y₂%4)/2))
    else c) 0
def orb (v : Nat) := ((List.range 8).bind (fun a =>
    (List.range 8).map (fun f => act v a f))).eraseDups

theorem coverage : (reps.bind orb).eraseDups.length=256 ∧
    (reps.bind orb).length=256 := by decide

def count (v : Nat) : Nat × Nat :=
  (List.range 256).foldl (fun t w =>
     let b := B w ^^^ v
     if wt (B v ^^^ w) + wt b + wt w + wt v == 8 then
       (t.1+1,t.2 + (1-(wt (b &&& v)+wt w)%2))
     else t) (0,0)
def total :=
  reps.foldl (fun t v =>
    let n := (orb v).length
    let r := count v
    (t.1+n*r.1,t.2+n*r.2)) ((0,0) : Nat × Nat)
theorem tally : total=(300,172) := by decide
theorem signed : 2*total.2-total.1=44 := by rw [tally];decide
#print axioms coverage
#print axioms tally
#print axioms signed
end Four193
