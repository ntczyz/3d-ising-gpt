import Mirror150Renew
open Mirror150 Finset
open scoped Matrix BigOperators
noncomputable section
namespace Words155
variable {X : Type*} [Fintype X]

def form (H : Sq X) (v : X → ℝ) := ∑ i,v i*(H *ᵥ v) i

def PSD (H : Sq X) : Prop := Hᵀ=H ∧ ∀ v,0≤form H v

def SPD (H : Sq X) : Prop := Hᵀ=H ∧ ∀ v,v≠0 → 0<form H v

end Words155

