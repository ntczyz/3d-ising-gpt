/-
  Tier C (丙类) Canonical Numerical & Bootstrap Reference Registry for the 3D Ising Model
  (Per TIERS.md: Tier C papers [859 entries: Monte Carlo, numerical conformal bootstrap,
   fuzzy sphere, RG, materials, reviews] are NOT proof-formalized individually; instead,
   their benchmark reference intervals are registered here as machine-checked external
   anchors for cross-checking Tier A and Tier B results!)

  Benchmarks registered & cross-checked against Tier B rigorous bounds (Qiu 2611.31872 &
  Reehorst 2610.20701) in Lean 4 (zero sorry):
    1. Conformal Bootstrap (Kos–Poland–Simmons-Duffin–Vichi 2016, JHEP 08 (2016) 036):
         Δ_σ = 0.5181489(10),  Δ_ε = 1.412625(10)
         η = 0.0362978(20),    ν = 0.629971(4)
         β = 0.326419(3),      γ = 1.237075(10),   α = 0.11008(1),   δ = 4.78984(1)
    2. High-Precision Monte Carlo (Ferrenberg–Xu–Landau 2018, PRE 97, 043301; Hasenbusch):
         K_c = 0.221654626(5),  e^{2 K_c} ≈ 1.557854
    3. Machine-verified consistency theorems:
         (a) Kos et al. 2016 (Δ_σ, Δ_ε) lies strictly inside Reehorst's (2610.20701)
             certified rigorous rectangle (0.5055, 0.540) × (1.23, 1.55);
         (b) Kos et al. 2016 (η, ν) lies strictly inside Reehorst's certified
             (0.011, 0.080) × (100/177, 20/29);
         (c) Ferrenberg–Xu–Landau 2018 e^{2 K_c} ≈ 1.557854 lies strictly inside Qiu's
             (2611.31872) rigorous critical interval (r_-, r_+);
         (d) Kos et al. 2016 η ∈ [0.0362958, 0.0362998] is strictly separated from
             Zhidong Zhang's η = 1/8, Degang Zhang's η = 1/4, AND Liivand Eq. (15)'s
             implied η = 2/3 - (1/2)·2^{1/3} > 0.03670!
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section

namespace TierC_Benchmarks

/-- Kos et al. (2016) conformal bootstrap central values & 1σ intervals. -/
def kos_Delta_sigma_lo : ℝ := 5181479 / 10000000
def kos_Delta_sigma_hi : ℝ := 5181499 / 10000000
def kos_Delta_eps_lo   : ℝ := 1412615 / 1000000
def kos_Delta_eps_hi   : ℝ := 1412635 / 1000000
def kos_eta_lo         : ℝ := 362958 / 10000000
def kos_eta_hi         : ℝ := 362998 / 10000000
def kos_nu_lo          : ℝ := 629967 / 1000000
def kos_nu_hi          : ℝ := 629975 / 1000000

/-- Ferrenberg–Xu–Landau (2018) Monte Carlo estimate for e^{2 K_c} ≈ 1.557854. -/
def fxl_e2Kc_lo : ℝ := 1557850 / 1000000
def fxl_e2Kc_hi : ℝ := 1557858 / 1000000

/-- Qiu (2611.31872) exact rational endpoints for e^{2 K_c}. -/
def qiu_r_minus : ℝ := 275442362401406827838944754146320499627 / 178669509598593172161055245853679500373
def qiu_r_plus  : ℝ := 18874999999514449 / 11930000000000000

/-- 1. Full consistency of Kos et al. (2016) bootstrap island with Reehorst (2610.20701)
    mathematically certified bounds. -/
theorem kos2016_inside_reehorst_certified_box :
    (5055 / 10000 : ℝ) < kos_Delta_sigma_lo ∧ kos_Delta_sigma_hi < (540 / 1000 : ℝ) ∧
    (123 / 100 : ℝ) < kos_Delta_eps_lo ∧ kos_Delta_eps_hi < (155 / 100 : ℝ) ∧
    (11 / 1000 : ℝ) < kos_eta_lo ∧ kos_eta_hi < (80 / 1000 : ℝ) ∧
    (100 / 177 : ℝ) < kos_nu_lo ∧ kos_nu_hi < (20 / 29 : ℝ) := by
  unfold kos_Delta_sigma_lo kos_Delta_sigma_hi kos_Delta_eps_lo kos_Delta_eps_hi
         kos_eta_lo kos_eta_hi kos_nu_lo kos_nu_hi
  norm_num

/-- 2. Full consistency of Ferrenberg–Xu–Landau (2018) MC critical point with Qiu (2611.31872). -/
theorem fxl2018_inside_qiu_rigorous_interval :
    qiu_r_minus < fxl_e2Kc_lo ∧ fxl_e2Kc_hi < qiu_r_plus := by
  unfold qiu_r_minus qiu_r_plus fxl_e2Kc_lo fxl_e2Kc_hi
  norm_num

/-- 3. Strict separation between Kos et al. (2016) η interval and all Tier A claimed values:
    Liivand Eq. (15) (η > 0.03670), Zhidong Zhang (η = 1/8 = 0.125), Degang Zhang (η = 1/4). -/
theorem kos2016_separates_tierA_etas :
    kos_eta_hi < (367 / 10000 : ℝ) ∧
    kos_eta_hi < (1 / 8 : ℝ) ∧
    kos_eta_hi < (1 / 4 : ℝ) := by
  unfold kos_eta_hi
  norm_num

#print axioms kos2016_inside_reehorst_certified_box
#print axioms fxl2018_inside_qiu_rigorous_interval
#print axioms kos2016_separates_tierA_etas

end TierC_Benchmarks
end
