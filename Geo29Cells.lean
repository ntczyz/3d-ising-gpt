import Geo29
namespace Geo29
open Face
def region (c : Cell) (N : ℤ) (p : P) : Prop :=
  match c with
  | .oct => (-N≤ell mm p ∧ ell mm p<N) ∧ (-N≤ell mp p ∧ ell mp p<N) ∧ (-N≤ell pm p ∧ ell pm p<N) ∧ (-N≤ell pp p ∧ ell pp p<N)
  | .pos => ell mm p<0 ∧ 0≤ell mp p ∧ 0≤ell pm p ∧ ell pp p<2*N
  | .neg => 0≤ell mm p ∧ ell mp p<0 ∧ ell pm p<0 ∧ -(2*N)≤ell pp p
inductive Child | o0p | o0m | o1p | o1m | o2p | o2m | ot0 | ot1 | ot2 | ot3 | ot4 | ot5 | ot6 | ot7 | neg0 | neg1 | neg2 | neg3 | negc | pos0 | pos1 | pos2 | pos3 | posc deriving DecidableEq, Repr
structure Desc where
  outer : Cell
  inner : Cell
  shift : P
  bits : Bool × Bool × Bool × Bool

def desc : Child → Desc
  | .o0p => ⟨.oct,.oct,(1,0,0),(false,false,true,true)⟩
  | .o0m => ⟨.oct,.oct,((-1),0,0),(true,true,false,false)⟩
  | .o1p => ⟨.oct,.oct,(0,1,0),(false,true,false,true)⟩
  | .o1m => ⟨.oct,.oct,(0,(-1),0),(true,false,true,false)⟩
  | .o2p => ⟨.oct,.oct,(0,0,1),(true,true,true,true)⟩
  | .o2m => ⟨.oct,.oct,(0,0,(-1)),(false,false,false,false)⟩
  | .ot0 => ⟨.oct,.neg,(0,0,0),(true,false,false,false)⟩
  | .ot1 => ⟨.oct,.pos,(0,(-1),(-1)),(false,false,true,false)⟩
  | .ot2 => ⟨.oct,.pos,((-1),0,(-1)),(false,true,false,false)⟩
  | .ot3 => ⟨.oct,.neg,(1,1,0),(false,false,false,true)⟩
  | .ot4 => ⟨.oct,.pos,((-1),(-1),0),(true,true,true,false)⟩
  | .ot5 => ⟨.oct,.neg,(1,0,1),(true,false,true,true)⟩
  | .ot6 => ⟨.oct,.neg,(0,1,1),(true,true,false,true)⟩
  | .ot7 => ⟨.oct,.pos,(0,0,0),(false,true,true,true)⟩
  | .neg0 => ⟨.neg,.neg,(0,0,0),(false,true,true,true)⟩
  | .neg1 => ⟨.neg,.neg,((-1),(-1),0),(true,true,true,false)⟩
  | .neg2 => ⟨.neg,.neg,((-1),0,(-1)),(false,true,false,false)⟩
  | .neg3 => ⟨.neg,.neg,(0,(-1),(-1)),(false,false,true,false)⟩
  | .negc => ⟨.neg,.oct,((-1),(-1),(-1)),(false,true,true,false)⟩
  | .pos0 => ⟨.pos,.pos,(0,0,0),(true,false,false,false)⟩
  | .pos1 => ⟨.pos,.pos,(1,1,0),(false,false,false,true)⟩
  | .pos2 => ⟨.pos,.pos,(1,0,1),(true,false,true,true)⟩
  | .pos3 => ⟨.pos,.pos,(0,1,1),(true,true,false,true)⟩
  | .posc => ⟨.pos,.oct,(1,1,1),(true,false,false,true)⟩
def translate (p t : P) (R : ℤ) : P := (p.1-R*t.1,p.2.1-R*t.2.1,p.2.2-R*t.2.2)
def signature (c : Cell) (R : ℤ) (p : P) := (code c R p mm,code c R p mp,code c R p pm,code c R p pp)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem actual_child (j : Child) (R : ℤ) (p : P) (outer : region (desc j).outer (2*R) p) :
    region (desc j).inner R (translate p (desc j).shift R) ↔ signature (desc j).outer R p = (desc j).bits := by
  obtain ⟨x,y,z⟩ := p
  cases j <;> simp [region,desc,translate,signature,code,threshold,ell,sx,sy,OctaBins28.layer] at * <;> omega
end Geo29
