import Sew226
set_option autoImplicit false
namespace Infra226
open Finset Real
noncomputable section
variable {V B : Type} [Fintype V] [Fintype B] [DecidableEq V] [DecidableEq B]

def mirror (e : Bool×B≃V) (b : Bool) (z : V→ℝ) (i : V) := z (e (b,(e.symm i).2))

def Panels (U : (V→ℝ)→ℝ) (d : (V→ℝ)→ℕ) (B : Type) [Fintype B] : Prop :=
  ∀z,0<d z → ∃ (e : Bool×B≃V) (H : (B→ℝ)→ℝ) (k : B→ℝ),
    (∀i,0≤k i) ∧
    (∀w,U w=H (half e w true)+H (half e w false)+
      ∑i,-k i/2*(half e w true i-half e w false i)^2) ∧
    d (mirror e true z)+d (mirror e false z)<2*d z

theorem mirror_cost (a b k d l r : ℕ) (h : 0<k) (s : a+b+k=d)
    (p : l=2*a) (q : r=2*b) : l+r<2*d := by omega

theorem mirrorSum (U : (V→ℝ)→ℝ) (z : V→ℝ) (e : Bool×B≃V) (a : ℝ)
    (H : (B→ℝ)→ℝ) (k : B→ℝ) (u : ∀i,0≤k i)
    (s : ∀w,U w=H (half e w true)+H (half e w false)+
      ∑i,-k i/2*(half e w true i-half e w false i)^2) :
    2*indexedSum U a z ≤ indexedSum U a (mirror e true z)+indexedSum U a (mirror e false z) := by
  have h (i j : Bool) : half e (mirror e i z) j=half e z i := by
    funext v
    simp only [half,mirror,Equiv.symm_apply_apply]
  rw [decompose e U H k s a z,decompose e U H k s a (mirror e true z),
    decompose e U H k s a (mirror e false z), h,h,h,h]
  exact pairedHalves _ _ _ _ _ u

theorem graphMax (U : (V→ℝ)→ℝ) (d : (V→ℝ)→ℕ) (a T : ℝ)
    (P : Panels U d B) (connected : ∀z,d z=0 → ∃s,z=fun _=>s)
    (h : ∀s, indexedSum U a (fun _=>s)≤T) (z : V→ℝ) :
    indexedSum U a z≤T := by
  let f := fun (g : V→V)=>indexedSum U a (fun i=>z (g i))
  let jumps := fun (g : V→V)=>d (fun i=>z (g i))
  have u (g : V→V) (q : jumps g=0) : f g ≤ T := by
    obtain ⟨c,hc⟩ := connected _ q
    dsimp only [f]
    rw [hc]
    exact h c
  have v (g : V→V) (q : 0<jumps g) :
      ∃ l r, 2*f g≤f l+f r ∧ jumps l+jumps r<2*jumps g := by
    obtain ⟨e,H,k,b,y,w⟩ := P _ q
    exact ⟨fun i=>g (e (true,(e.symm i).2)),fun i=>g (e (false,(e.symm i).2)),
      mirrorSum U _ e a H k b y,w⟩
  exact climb f jumps T u v id

#print axioms mirror_cost
#print axioms mirrorSum
#print axioms graphMax
end
end Infra226
