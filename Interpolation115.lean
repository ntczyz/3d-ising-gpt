import Mathlib.Algebra.Polynomial.Roots
namespace Interpolation115
open Polynomial
theorem identical {p : ℤ[X]} {nodes : Finset ℤ} (count : nodes.card = 17)
    (hd : p.natDegree ≤ 16) (vanish : ∀ z ∈ nodes, p.eval z = 0) : p = 0 := by
  by_contra nonzero
  have hsub : nodes.val ⊆ p.roots := by
    intro z hz
    exact (mem_roots nonzero).mpr (vanish z hz)
  have hle := card_le_degree_of_subset_roots hsub
  omega
end Interpolation115
