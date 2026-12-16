import Separation204

namespace Rim204
open Finset MovingPole148 PowerSeries
open scoped BigOperators
noncomputable section
variable {F : Type*} [Field F] [CharZero F] {f : Rows F} {B : ℕ → F}
variable {m n : ℕ}

def mixed (f : Rows F) (m n : ℕ) (i : Fin m × Fin n) : Rows F :=
  jet f i.1.val i.2.val

theorem obstruction_mixed (h : Band f B) (hn : NoRec B)
    (g : Fin m × Fin n → Polynomial F) (nzg : ∃ i, g i ≠ 0)
    (z : ∀ k, ∃ N : ℕ, ∀ r ≥ N,
      (∑ i, g i * coeff _ (2*r) (mixed f m n i)).coeff (r^2-k) = 0) : False := by
  let D := univ.sup fun i => (g i).natDegree
  have hD (i) : (g i).natDegree ≤ D := le_sup (f := fun i => (g i).natDegree) (mem_univ i)
  obtain ⟨⟨a,b⟩,hg⟩ := nzg
  obtain ⟨k,hk⟩ := nonrecurrence hn (fun j => g (a,j)) ⟨b,hg⟩ D (fun j => hD (a,j))
  obtain ⟨N,hN⟩ := z k
  let c := fun i : Fin m => ∑ j : Fin n, scan B (g (i,j)) j.val k D
  have vanish : ∀ r : ℕ, N+k+D+1 ≤ r → ∑ i, (2*(r:F))^i.val * c i = 0 := by
    intro r hr
    refine Eq.trans ?_ (hN r (by omega))
    rw [Polynomial.finset_sum_coeff,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    dsimp only [c]
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    exact (read_product h _ i.val j.val r k D (hD (i,j)) (by omega)).symm
  exact hk (separate c _ vanish a)

/-- If the even rows have a stable non-P-recursive rim, no finite
    polynomial expression in the rectangular array of transformed mixed
    jets can vanish unless it vanishes under every substitution.
    The scalar coefficients may even be V-series of uniformly bounded Q-degree. -/
theorem independent (h : Band f B) (hn : NoRec B)
    (p : Temp186.Relation (Polynomial F) (Fin m × Fin n))
    (hb : Temp186.bounded (gauge F) p) (live : ∃ w, ev w p ≠ 0) :
    ev (mixed f m n) p ≠ 0 := by
  classical
  intro zero
  obtain ⟨w,hw⟩ := live
  let x := mixed f m n
  obtain ⟨q,hq,hzero,nz⟩ := Temp186.reduce x w p hb zero hw
  have someOrder : ∃ d, ∃ i, coeff _ d (grad x q i) ≠ 0 := by
    by_contra! off
    obtain ⟨i,hi⟩ := nz
    apply hi
    ext r
    rw [off r i,map_zero]
  let d := Nat.find someOrder
  have lo : ∀ i, ∀ t < d, coeff _ t (grad x q i) = 0 := by
    intro i t ht
    by_contra no
    exact Nat.find_min someOrder ht ⟨i,no⟩
  apply obstruction_mixed h hn (fun i => coeff _ d (grad x q i)) (Nat.find_spec someOrder)
  intro k
  exact large_row x (fun i => jet_upper h.upper i.1.val i.2.val) q hq hzero d k lo

#print axioms obstruction_mixed
#print axioms independent
end
end Rim204
