import Obstruction40
namespace TraceMetric129
open Obstruction40

def neg (a : P) := a.map fun c => -c
def minus (a b : P) := plus a (neg b)
def sq (a : P) := times a a
def pow4 (a : P) := sq (sq a)
def bd : List (Nat × Nat) := [(0,3),(1,4),(2,5),(0,1),(1,2),(3,4),(4,5)]
def count (s : Nat) := (bd.filter fun e => s.testBit e.1 == s.testBit e.2).length
def powers : Nat → P
  | 0 => [1]
  | j+1 => let a := powers j; plus a (0::a)
def weights : Array P := Id.run do
  let p := (Array.range 21).map powers
  return (Array.range 64).map fun t => (List.range 64).foldl (fun a s => plus a
    p[count s + count t + ((List.range 6).filter (fun i => t.testBit i == s.testBit i)).length]!) []
def column (c r : Int) (k j : Nat) : Int :=
  let rev := 4*((k%2))+(k%4)/2*2+k/4
  let total (j : Nat) : Int := (if k=j then 1 else 0)+(if (7^^^k)=j then c else 0)+
    (if rev=j then r else 0)+(if (7^^^rev)=j then c*r else 0)
  total j / total k

-- The two commuting involutions are row reversal and global spin flip.
def block (A : Array P) (c r : Int) (i k : Nat) : P :=
  (List.range 8).foldl (fun a j => plus a ((A[i+8*j]!).map fun x => x*column c r k j)) []

structure Inv where
  tr : P
  adj : P
  det : P

def symm (A : Array P) (c : Int) : Inv := Id.run do
  let mat := (Array.range 9).map fun ij => block A c 1 (ij/3) (ij%3)
  let m := fun i j => mat[3*i+j]!
  let minor := fun i j k l => minus (times (m i k) (m j l)) (times (m i l) (m j k))
  return ⟨plus (m 0 0) (plus (m 1 1) (m 2 2)),
    plus (minor 0 1 0 1) (plus (minor 0 2 0 2) (minor 1 2 1 2)),
    plus (minus (times (m 0 0) (minor 1 2 1 2)) (times (m 0 1) (minor 1 2 0 2)))
      (times (m 0 2) (minor 1 2 0 1))⟩
def anti (A : Array P) (c : Int) : Inv :=
  let q := block A c (-1) 1 1
  ⟨q,[1],q⟩
def append (b c : Inv) : Inv :=
  ⟨plus b.tr c.tr,plus (times b.adj c.det) (times b.det c.adj),times b.det c.det⟩
def gap : P := Id.run do
  let a := weights
  let b := append (append (symm a 1) (anti a 1)) (append (symm a (-1)) (anti a (-1)))
  return minus (times (pow4 b.tr) (times (sq b.det) b.det)) (pow4 b.adj)
theorem all_coeff : gap.all (fun c => decide (0≤c))=true ∧ gap.any (fun c => decide (0<c))=true := by native_decide
theorem strict (u : ℝ) (hu : 0<u) : 0<val u gap := by
  apply val_pos gap u hu
  · intro c hc; exact of_decide_eq_true (List.all_eq_true.mp all_coeff.1 c hc)
  · obtain ⟨c,hc,hpos⟩ := List.any_eq_true.mp all_coeff.2
    exact ⟨c,hc,of_decide_eq_true hpos⟩

theorem trace_condition {F : Type} [Field F] (tr det adj g : F)
    (h : tr*det=g*adj) (hg : g^4=det) (nz : det ≠ 0) :
    tr^4*det^3-adj^4=0 := by
  apply (mul_eq_zero.mp (_ : (tr^4*det^3-adj^4)*det=0)).resolve_right nz
  have q := congrArg (fun v : F => v^4) h
  simp only [mul_pow,hg] at q
  linear_combination q
end TraceMetric129

