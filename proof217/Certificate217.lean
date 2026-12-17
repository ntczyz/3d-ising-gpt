import Displaced217
import Grid217
import Couple217
import Width215
set_option autoImplicit false
namespace Squeeze217
open Filter
open scoped Topology
noncomputable section

structure BlockData (U L : ℕ→ℝ→ℝ) (m : ℝ→ℝ) where
  Ucont : ∀n,Continuous (U n)
  Lcont : ∀n,Continuous (L n)
  tempU : ∀n,Antitone (U n)
  tempL : ∀n,Antitone (L n)
  order : ∀x∈Set.Icc (0:ℝ) 1,
    Antitone (fun n => U n x) ∧ Monotone (fun n => L n x)
  upper : ∀x∈Set.Icc (0:ℝ) 1,Tendsto (fun n => U n x) atTop (𝓝 ((m x)^2))
  bulk : ℝ→ℕ→ℝ
  finite : ℝ→ℕ→ℕ→ℝ
  limit : ∀x∈Set.Icc (0:ℝ) 1,∀r,0<r →
    Tendsto (finite x r) atTop (𝓝 (bulk x r))
  second : ∀x∈Set.Icc (0:ℝ) 1,∀r,0<r → (m x)^2 ≤ bulk x r
  candidate : ∀x∈Set.Icc (0:ℝ) 1,∀r n,0<r → r≤n → finite x r n-6/(r:ℝ)≤L n x
  safe : ∀x∈Set.Icc (0:ℝ) 1,∀n,0≤L n x ∧ L n x≤(m x)^2 ∧ 0≤m x

theorem terminate (U L : ℕ→ℝ→ℝ) (m : ℝ→ℝ) (B : BlockData U L m)
    (ε : ℝ) (p : 0<ε) : ∀ᶠn in atTop, test U L n (ε^2) := by
  apply gridLimit _ _ B.Ucont B.Lcont B.order _ _ (by positivity)
  intro x hx e he
  exact (upperSqueeze (fun n => U n x) (fun n => L n x) (B.bulk x) (m x)
    (B.finite x) (B.upper x hx) (B.limit x hx) (B.second x hx)
    (B.candidate x hx) e he).exists

theorem certified (U L : ℕ→ℝ→ℝ) (m : ℝ→ℝ) (B : BlockData U L m) (δ : ℝ)
    (w : 0<δ) (n : ℕ) (s : 0<n) (h : test U L n (δ^2))
    (x : ℝ) (u : x∈Set.Icc (0:ℝ) 1) :
    0≤Real.sqrt (U n x)-m x ∧ Real.sqrt (U n x)-m x≤δ ∧ m x-Real.sqrt (L n x)≤δ := by
  have gap := verified _ _ _ _ x s u.1 u.2 (B.tempU n) (B.tempL n) h
  have a : (m x)^2≤U n x := le_of_tendsto (B.upper x u)
    ((eventually_ge_atTop n).mono (fun _ hn => (B.order _ u).1 hn))
  obtain ⟨z,l,y⟩ := B.safe _ u n
  have p := z.trans (l.trans a)
  have b : m x≤Real.sqrt (U n x) := by
    nlinarith [Real.sqrt_nonneg (U n x),Real.sq_sqrt p]
  apply testGap _ _ _ _ (Real.sqrt_nonneg _) ((Real.sqrt_le_iff).mpr ⟨y,l⟩) b w.le
  rwa [Real.sq_sqrt p,Real.sq_sqrt z]

theorem allOutput (k : ℕ) (g G B e w b : ℝ)
    (h : (k:ℝ)*|G-b|≤B) (p : (k:ℝ)*|g-b|≤B)
    (u : |G-g|≤k*w) (q : w≤e^2/(2*B)) (d : 0≤w) (b1 : 0<B) (y : 0<e) :
    |G-g|≤e := by
  have t := noClip _ _ _ _ _ _ p h u d
  have r := (le_div_iff (by positivity)).mp q
  nlinarith [abs_nonneg (G-g)]

theorem momentWidth (J F p b m Z α δ : ℝ) (h : 0≤α) (a : α≤1/2)
    (M : b-m≤δ) (l : m-Z≤δ) (s : (1-α)^2*p≤J ∧ J≤(1+α)^2*p)
    (r : (1-α)^2*b≤F ∧ F≤(1+α)^2*b) (p1 : p≤1) (b1 : b≤1) :
    J/(1-α)^2-(J/(1+α)^2-F/(1-α)^2+Z) ≤ 32*α+2*δ := by
  exact (Pinned215.width _ _ _ _ _ _ h a s p1 r b1).trans (by linarith)

#print axioms terminate
#print axioms certified
#print axioms allOutput
#print axioms momentWidth
end
end Squeeze217
