import Bracket192

namespace Enclose198
open Filter
open scoped Topology BigOperators
noncomputable section

theorem atLimit {A B U V C : ℝ} (f g u v : ℕ → ℝ)
    (hf : Tendsto f atTop (𝓝 A)) (hg : Tendsto g atTop (𝓝 B))
    (hu : Tendsto u atTop (𝓝 U)) (hv : Tendsto v atTop (𝓝 V))
    (bound : ∀ n,0≤f n-g n ∧ f n-g n≤C*(u n-v n)) :
    0≤A-B ∧ A-B≤C*(U-V) :=
  ⟨ge_of_tendsto' (hf.sub hg) (fun n => (bound n).1),
   le_of_tendsto_of_tendsto' (hf.sub hg) (tendsto_const_nhds.mul (hu.sub hv))
     (fun n => (bound n).2)⟩

theorem enclose {A Ah U Uh V h L C X Y W a b c : ℝ}
    (hh : Ah-A≤C*(Uh-U)) (p : 0≤C) (left : V-h/L≤U)
    (right : A≤Ah) (ea : |X-Ah|≤a) (eb : |Y-Uh|≤b) (ec : |W-V|≤c) :
    X-a-C*(Y+b-W+c+h/L)≤A ∧ A≤X+a := by
  rw [abs_le] at ea eb ec
  have h1 : Uh-U≤Y+b-W+c+h/L := by linarith
  constructor
  · linarith only [hh,mul_le_mul_of_nonneg_left h1 p,ea]
  · linarith only [right,ea]

theorem certified {A Ah U Uh V h L C X Y W a b c P₀ P₁ Q₀ Q₁ : ℝ}
    (d : P₁-P₀ ≤ L*U) (e : L*V≤Q₁-Q₀)
    (i : P₀≤Q₀) (j : Q₁≤P₁+h) (len : 0<L)
    (hh : Ah-A≤C*(Uh-U)) (p : 0≤C)
    (right : A≤Ah) (ea : |X-Ah|≤a) (eb : |Y-Uh|≤b) (ec : |W-V|≤c) :
    X-a-C*(Y+b-W+c+h/L)≤A ∧ A≤X+a :=
  enclose hh p (Bracket192.secant _ _ _ _ _ _ _ _ d e i j len) right ea eb ec

#print axioms atLimit
#print axioms enclose
#print axioms certified
end
end Enclose198
