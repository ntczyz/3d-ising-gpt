import Bridge155Lower
open scoped Matrix BigOperators
open Finset Mirror150
noncomputable section
namespace Bridge155
universe u
variable {X : Type u} [Fintype X] [DecidableEq X]

theorem tri_full (D : X → ℝ) (V : X → X → ℝ)
    (vf : Full V) (pd : ∀ x,D x≠0) (pv : ∀ x y,V x y≠0)
    (Good : ∀ Y : Type u, [Fintype Y] → [DecidableEq Y] → ∀ r, Halo X Y r → Prop)
    (one : ∀ {Y : Type u} [Fintype Y] [DecidableEq Y] (h : Halo X Y 1),
      Good Y 1 h → ∀ s, Full (fun i j => h i j (fun _ => s)))
    (two : ∀ {Y : Type u} [Fintype Y] [DecidableEq Y] (h : Halo X Y 2),
      Good Y 2 h → Full (fun p q : X×Y => V p.1 q.1 *
        h p.2 q.2 (corn p.1 (fun i : Fin 0 => i.elim0) q.1)))
    (step : ∀ {Y : Type u} [Fintype Y] [DecidableEq Y] {r : ℕ} (h : Halo X Y (r+2)),
      Good Y (r+2) h → Good (X×Y) r (shell D V h))
    {Y : Type u} [Fintype Y] [DecidableEq Y] {n : ℕ} (h : Halo X Y (n+1)) :
    Good Y (n+1) h → Strong D V h := by
  induction n using Nat.strong_induction_on generalizing Y with
  | h n ih =>
    intro ok
    match n with
    | 0 => exact lower_zero h (one h ok)
    | 1 => exact lower_one h (two h ok)
    | j+2 => exact lower_step vf pd pv h (ih j (by omega) (shell D V h) (step h ok))

theorem forget {Y : Type*} [Fintype Y] [DecidableEq Y] [Unique Y]
    {D : X → ℝ} {V : X → X → ℝ} {n : ℕ} {H : Line X (n+1) → ℝ}
    (strong : Strong D V (fun (_ _ : Y) => H)) (s : X) :
    Full (fun a d => tri D V s n a d H) := by
  intro c z j
  apply strong s (fun q => c q.1) _ (j,default)
  intro p
  rw [Fintype.sum_prod_type]
  simp [lower,z]

#print axioms tri_full
#print axioms forget
end Bridge155
