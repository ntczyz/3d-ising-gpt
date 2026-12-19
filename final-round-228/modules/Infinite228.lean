import Table228
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

open Real Filter
open scoped Topology

theorem boundedTable (q:ℝ) (h:0≤q) (k:q≤1) : bounded (table q) := by
  intro n hn
  obtain ⟨r,e,u,ez,f⟩ := torSplit (2*n+3) q h k (by omega)
  rw [←stableTable _ q h k r e u n (by omega)]
  exact momentBound _ n ez (antiFold _ _ ez f
    (gasPos _ _ _ h (spinEmpty _ _ _)) (gasMono _ _ _ h)) hn

theorem cubicGas (q u:ℝ) (h:0≤q) (k:q≤1) (hu:u∈Set.Icc 0 1) :
    Tendsto (fun L:ℕ=>log (gas Finset.card (edges (L+3)) q (fug u))/Fintype.card (Tor (L+3)))
      atTop (𝓝 (log 2-log (1+u)-∑' j,term (table q) (1-u^2) j)) := by
  have p (L:ℕ) := torSplit (L+3) q h k (by omega)
  let r (L:ℕ) := (p L).choose
  have hp (L:ℕ) := (p L).choose_spec
  apply gasLimit (A:=fun L=>Tor (L+3)) (B:=fun L=>Finset (Tor (L+3)))
    (fun _=>Finset.card) (fun L=>edges (L+3)) q (fun L i=>axis (r L i)) (table q)
    u h hu (fun L=>spinEmpty _ _ _) (fun L=>(hp L).2.2.1) (fun L=>(hp L).2.2.2)
  intro n
  filter_upwards [eventually_ge_atTop (2*n)] with L l
  exact stableTable _ q h k (r L) (hp L).1 (hp L).2.1 n (by omega)

#print axioms boundedTable
#print axioms cubicGas

end Audit228
end
