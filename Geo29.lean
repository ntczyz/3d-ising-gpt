import OctaBins28
namespace Geo29
abbrev P := OctaBins28.P
inductive Face | mm | mp | pm | pp deriving DecidableEq, Repr
inductive Dir | x | y | z deriving DecidableEq, Repr
inductive Cell | oct | pos | neg deriving DecidableEq, Repr
open Face
def sx : Face → ℤ | mm | mp => -1 | _ => 1
def sy : Face → ℤ | mm | pm => -1 | _ => 1
def ell (f : Face) (p : P) := OctaBins28.layer (sx f) (sy f) p
def threshold : Cell → ℤ → Face → ℤ
  | .oct, _, _ => 0
  | .pos, R, mm => -2*R
  | .neg, R, mm => 2*R
  | .pos, R, _ => 2*R
  | .neg, R, _ => -2*R
def code (c : Cell) (R : ℤ) (p : P) (f : Face) := decide (threshold c R f ≤ ell f p)
def parent : Cell → ℤ → P → Prop
  | .oct,R,p => ∀ f, -2*R ≤ ell f p ∧ ell f p < 2*R
  | .pos,R,p => ell mm p<0 ∧ 0≤ell mp p ∧ 0≤ell pm p ∧ ell pp p<4*R
  | .neg,R,p => 0≤ell mm p ∧ ell mp p<0 ∧ ell pm p<0 ∧ -(4*R)≤ell pp p

-- Strict plane comparison on (16x+1,16y+2,16z+4); all four offsets are positive.
theorem shifted_side (f : Face) (p : P) (c : ℤ) :
    16*c < sx f*(16*p.1+1)+sy f*(16*p.2.1+2)+(16*p.2.2+4) ↔ c≤ell f p := by
  cases f <;> simp [sx,sy,ell,OctaBins28.layer] <;> omega

def tip : Dir → P → P | .x,(x,y,z) => (x+1,y,z) | .y,(x,y,z) => (x,y+1,z)
                       | .z,(x,y,z) => (x,y,z+1)
def slope : Face → Dir → ℤ | f,.x => sx f | f,.y => sy f | _,.z => 1
theorem step (f : Face) (d : Dir) (p : P) : ell f (tip d p)=ell f p+slope f d := by
  obtain ⟨x,y,z⟩ := p
  cases f <;> cases d <;> simp [ell,OctaBins28.layer,slope,sx,sy,tip] <;> omega
theorem signed_unit (f : Face) (d : Dir) : slope f d=1 ∨ slope f d= -1 := by
  cases f <;> cases d <;> decide
def flip (c : Cell) (R : ℤ) (p : P) (d : Dir) (f : Face) :=
  code c R p f != code c R (tip d p) f
def owner (c : Cell) (R : ℤ) (p : P) (d : Dir) : Option Face :=
  let h := flip c R p d
  if h mm then some mm else if h mp then some mp else if h pm then some pm
  else if h pp then some pp else none
theorem owner_none (c R p d) : owner c R p d=none ↔ code c R p=code c R (tip d p) := by
  simp only [owner]
  by_cases a : flip c R p d mm <;> by_cases b : flip c R p d mp <;>
    by_cases e : flip c R p d pm <;> by_cases f : flip c R p d pp <;>
    simp_all [flip] <;> first | (funext j; cases j <;> assumption) |
      (intro eq; simp_all [eq])
theorem owner_flips (c R p d f) (h : owner c R p d=some f) : flip c R p d f := by
  simp only [owner] at h
  split at h <;> simp_all
  split at h <;> simp_all
  split at h <;> simp_all
  obtain ⟨hc,rfl⟩ := h
  exact hc
theorem tail_layer (c R p d f) (h : owner c R p d=some f) :
    ell f p=threshold c R f-(if slope f d=1 then 1 else 0) := by
  have v := owner_flips _ _ _ _ _ h
  simp only [flip,code,step] at v
  simp at v
  rcases signed_unit f d with s|s <;> simp [s] <;> omega
end Geo29
