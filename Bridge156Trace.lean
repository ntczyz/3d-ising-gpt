import Bridge156
open Finset Tile148 Pauli149 Mirror150 Bridge155 Corner155 Corner156
open scoped BigOperators Matrix
noncomputable section
namespace Bridge156
variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}

def fixed (D : X → ℝ) (V : X → X → ℝ) (c : X) (n : ℕ) :=
  ∑ p : Field X n, if p none none = c then lattice D V p else 0

def corner (D : X → ℝ) (V : X → X → ℝ) (c : X) (n : ℕ) : Sq (Line X n) :=
  fun u v => wire D V c u * rect D V u v

theorem fixed_axes (D : X → ℝ) (V : X → X → ℝ) (c : X) (n : ℕ) :
    fixed D V c n =
      ∑ u,∑ l,∑ b,∑ r,∑ a,∑ d,∑ e,∑ f,
        lattice D V (join (n:=n) c u l b r a d e f) := by
  rw [fixed,←Equiv.sum_comp (parts X n)]
  simp only [Fintype.sum_prod_type,show ∀ y u l b r a d e f,
      parts X n (y,u,l,b,r,a,d,e,f) = join y u l b r a d e f from fun _ _ _ _ _ _ _ _ _ => rfl]
  rw [sum_eq_single c]
  · simp only [show ∀ u l b r a d e f, join (n:=n) c u l b r a d e f none none = c from
      fun _ _ _ _ _ _ _ _ => rfl,if_true]
  · intro y _ ne
    simp [join,ne]
  · intro h
    exact (h (mem_univ _)).elim

theorem trace_four (M : Sq X) :
    Matrix.trace (M^4) = ∑ u, ∑ l, ∑ b, ∑ r, M u l * M l b * M b r * M r u := by
  rw [show M^4=M*(M*(M*M)) from by simp [pow_succ',mul_assoc]]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,mul_sum,mul_assoc]

theorem axes (D : X → ℝ) (V : X → X → ℝ) (c : X) (u l b r : Line X n) :
    (∑ a,∑ d,∑ e,∑ f,lattice D V (join c u l b r a d e f)) =
      D c * (corner D V c n u l * corner D V c n l b *
        corner D V c n b r * corner D V c n r u) := by
  unfold corner
  rw [rect_swap D V l b,rect_swap D V r u]
  simp only [lattice_join, ←mul_sum,←sum_mul,rect]
  ring

theorem fixed_trace (D : X → ℝ) (V : X → X → ℝ) (c : X) (n : ℕ) :
    fixed D V c n = D c * Matrix.trace ((corner D V c n)^4) := by
  rw [fixed_axes,trace_four]
  simp only [axes,mul_sum]

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem physical (t : ℝ) (F : Finset (I×I)) (c : Config I) (n : ℕ) :
    fixed (plane t F) (V t) c n = plane t F c * Matrix.trace ((dressed t F c n)^4) :=
  fixed_trace (plane t F) (V t) c n

#print axioms fixed_axes
#print axioms trace_four
#print axioms fixed_trace
#print axioms physical
end Bridge156
