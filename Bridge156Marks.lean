import Bridge156Trace
open Finset Tile148 Pauli149 Mirror150 Bridge155 Corner155 Corner156
open scoped BigOperators Matrix
noncomputable section
namespace Bridge156
variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}

abbrev Mark (X : Type*) (n : ℕ) := Line X n → Line X n → Patch X n → ℝ

def observe (g h k m : Mark X n) (p : Field X n) : ℝ :=
  let (_c,u,l,b,r,a,d,e,f) := (parts X n).symm p
  g u l a * h l b f * k b r e * m r u d

def inserted (D : X → ℝ) (V : X → X → ℝ) (c : X) (g : Mark X n) :
    Sq (Line X n) :=
  fun u v => wire D V c u * ∑ a, grid D V u v a * g u v a

def reverseInserted (D : X → ℝ) (V : X → X → ℝ) (c : X) (g : Mark X n) :
    Sq (Line X n) :=
  fun u v => wire D V c u * ∑ a, grid D V v u a * g u v a

def marked (D : X → ℝ) (V : X → X → ℝ) (c : X) (q : Field X n → ℝ) :=
  ∑ p, if p none none = c then lattice D V p * q p else 0

theorem inserted_one (D : X → ℝ) (V : X → X → ℝ) (c : X) (n : ℕ) :
    inserted D V c (fun _ _ _ => 1) = corner D V c n := by
  funext u v
  simp [inserted,corner,rect]

theorem reverse_one (D : X → ℝ) (V : X → X → ℝ) (c : X) (n : ℕ) :
    reverseInserted D V c (fun _ _ _ => 1) = corner D V c n := by
  funext u v
  rw [reverseInserted,corner,rect_swap D V u v]
  simp [rect]

theorem marked_axes (D : X → ℝ) (V : X → X → ℝ) (c : X) (q : Field X n → ℝ) :
    marked D V c q =
      ∑ u,∑ l,∑ b,∑ r,∑ a,∑ d,∑ e,∑ f,
        lattice D V (join c u l b r a d e f) * q (join c u l b r a d e f) := by
  rw [marked,←Equiv.sum_comp (parts X n)]
  simp only [Fintype.sum_prod_type,show ∀ y u l b r a d e f,
      parts X n (y,u,l,b,r,a,d,e,f) = join y u l b r a d e f from fun _ _ _ _ _ _ _ _ _ => rfl]
  rw [sum_eq_single c]
  · simp only [show ∀ u l b r a d e f, join (n:=n) c u l b r a d e f none none = c from
      fun _ _ _ _ _ _ _ _ => rfl,if_true]
  · intro y _ ne
    simp [join,ne]
  · intro h
    exact (h (mem_univ _)).elim

theorem trace_ordered (A B C H : Sq X) : Matrix.trace (A * B * C * H) =
    ∑ u, ∑ l, ∑ b, ∑ r, A u l * B l b * C b r * H r u := by
  simp only [mul_assoc,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,mul_sum]

theorem marks_contract (D : X → ℝ) (V : X → X → ℝ) (c : X) (g h k m : Mark X n)
    (u l b r : Line X n) :
    (∑ a,∑ d,∑ e,∑ f, lattice D V (join c u l b r a d e f) *
      observe g h k m (join c u l b r a d e f)) =
      D c * (inserted D V c g u l * reverseInserted D V c h l b *
        inserted D V c k b r * reverseInserted D V c m r u) := by
  have z (a d e f : Patch X n) :
      lattice D V (join c u l b r a d e f) * observe g h k m (join c u l b r a d e f) =
      D c * wire D V c u * wire D V c l * wire D V c b * wire D V c r *
      (grid D V u l a * g u l a) * (grid D V u r d * m r u d) *
        (grid D V b r e * k b r e) * (grid D V b l f * h l b f) := by
    rw [lattice_join,show observe g h k m (join c u l b r a d e f) =
      g u l a * h l b f * k b r e * m r u d from rfl]
    ring
  simp only [z,←mul_sum,←sum_mul,inserted,reverseInserted]
  ring

theorem marked_trace (D : X → ℝ) (V : X → X → ℝ) (c : X) (g h k m : Mark X n) :
    marked D V c (observe g h k m) =
    D c * Matrix.trace (inserted D V c g * reverseInserted D V c h *
      inserted D V c k * reverseInserted D V c m) := by
  rw [marked_axes,trace_ordered]
  simp only [marks_contract,mul_sum]

#print axioms inserted_one
#print axioms reverse_one
#print axioms marked_trace
end Bridge156
