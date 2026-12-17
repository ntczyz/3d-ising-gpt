import Abel214
import Focus214
import Couple214
namespace Boundary214
open Kernel202 Filter
open scoped Topology
noncomputable section
variable {X : Type*}

theorem posToRadii (M : X → ℝ → ℝ) (m : X → ℝ)
    (e : ∀ d : ℝ,0<d → ∃ a : ℝ,a<1 ∧ ∀ x r,a<r → r<1 → |M x r-m x| ≤ d)
    (j : ℕ) (d : ℝ) (hd : 0<d) :
    ∀ᶠ N in atTop, ∀ x, |M x (radius N^(j+1))-m x|≤d := by
  obtain ⟨a,ha,h⟩ := e d hd
  have top : Tendsto (fun N : ℕ => 2*(N:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun N => by linarith [Nat.cast_nonneg (α:=ℝ) N])
      tendsto_natCast_atTop_atTop
  have z : Tendsto radius atTop (𝓝 1) := by
    have y := (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop)).sub
      ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop top)
    simpa only [sub_zero] using y
  have y : Tendsto (fun N => radius N^(j+1)) atTop (𝓝 1) := by simpa using z.pow (j+1)
  filter_upwards [y.eventually (lt_mem_nhds ha),eventually_ge_atTop 1] with N h1 hn x
  obtain ⟨p,u,_⟩ := radius_bounds N hn
  exact h x _ h1 (pow_lt_one p.le u (by omega))

theorem through (u U B : X → ℕ → ℝ) (M : X → ℝ → ℝ) (m p : X → ℝ)
    (h : ∀ x,falls (U x) (B x)) (v : ∀ x, Tendsto (U x) atTop (𝓝 (p x)))
    (b : ∀ x n, 0≤B x n ∧ B x n≤3) (g : ∀ x,increments (B x))
    (stable : ∀ x, ∀ n : ℕ, (n:ℝ)*B x n=linearB (u x) n)
    (mag : ∀ x r, 0<r → r<1 → HasSum (fun n => u x (n+1)*r^(n+1)) ((1-M x r)/2))
    (e : ∀ d : ℝ,0<d → ∃ a : ℝ,a<1 ∧ ∀ x r,a<r → r<1 → |M x r-m x| ≤ d)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ N in atTop, ∀ x,
      |pressure (U x N) (U x (2*N)) (mass N) (mass (2*N))-p x| ≤ ε/N ∧
      |ordered (U x N) (U x (2*N)) (mass N) (mass (2*N))-m x|≤ε := by
  have iq (x : X) (r : ℝ) (hr : 0 < r) (hu : r<1) :=
    AbelExact (u x) (B x) r (M x r) hr hu (b x) (stable x) (mag x r hr hu)
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (transferUniform B M m b g iq (posToRadii M m e) ε hε)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with n hn h1 x
  exact united (U x) (B x) (h x) n h1 (p x) (m x) ε hε.le
    (fun i hi => (hN i (by omega) x).le) (v x)

#print axioms posToRadii
#print axioms through
end
end Boundary214
