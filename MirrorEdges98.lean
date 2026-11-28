import Sparse57
namespace MirrorEdges98
open Sparse57 (Point dirs shift)

def half (a : Point) : Point := (a.1,-a.2.1,-a.2.2)
def coord (a : Point) : Point := (a.1,a.2.1,-a.2.2)
def diag (a : Point) : Point := (a.1,a.2.2,a.2.1)
def fixed (f : Point → Point) (a b : Point) : Prop :=
  (f a=a ∧ f b=b) ∨ (f a=b ∧ f b=a)

-- Endpoints are unordered: in particular these theorems also eliminate
-- any edge preserved by exchanging its endpoints.
theorem geometry (a s : Point) (h : s ∈ dirs) :
    (fixed half a (shift a s) ↔ a.2.1=0 ∧ a.2.2=0 ∧ s.2.1=0 ∧ s.2.2=0) ∧
    (fixed coord a (shift a s) ↔ a.2.2=0 ∧ s.2.2=0) ∧
    (fixed diag a (shift a s) ↔ a.2.1=a.2.2 ∧ s.2.1=0 ∧ s.2.2=0) := by
  obtain ⟨x,y,z⟩ := a
  simp [Sparse57.dirs] at h
  rcases h with h|h|h|h|h|h <;> subst s <;>
    simp [fixed,half,coord,diag,Sparse57.shift,Prod.mk.injEq] <;>
    repeat' apply And.intro
  all_goals omega
end MirrorEdges98
