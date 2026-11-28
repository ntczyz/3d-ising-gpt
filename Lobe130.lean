import Overlap129

namespace Lobe130
open Overlap129
open scoped BigOperators
variable {A B E H : Type} [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B] [Fintype E] [Fintype H]
abbrev Apex (A B : Type) := Option (A ⊕ B)
def inl (i : Option A) : Apex A B := i.map Sum.inl
def inr (j : Option B) : Apex A B := j.map Sum.inr
def glue (u : E → Option A) (v : H → Option B) : E ⊕ H → Apex A B :=
  Sum.elim (inl ∘ u) (inr ∘ v)
def app (s : Spins (Option A)) (b : Spins B) : Spins (Apex A B)
  | none => s none
  | some (.inl i) => s (some i)
  | some (.inr j) => xor (s none) (b j)
def pinned (b : Spins B) : Spins (Option B) := fun j => j.elim false b

def decomp : Spins (Apex A B) ≃ Spins (Option A) × Spins B where
  toFun s := (s ∘ inl,fun j => xor (s none) (s (.some (.inr j))))
  invFun p := app p.1 p.2
  left_inv s := by
    funext x
    cases x with
    | none => rfl
    | some x =>
      cases x with
      | inl i => rfl
      | inr j => cases h : s none <;> cases e : s (some (.inr j)) <;> simp [app,inl,h,e]
  right_inv p := by
    rcases p with ⟨s,b⟩
    apply Prod.ext
    · funext i; cases i <;> rfl
    · funext j; cases h : s none <;> cases e : b j <;> simp [app,h,e]

theorem left_spin (s : Spins (Option A)) (b : Spins B) (i : Option A) :
    app s b (inl i) = s i := by cases i <;> rfl
theorem right_spin (s : Spins (Option A)) (b : Spins B) (j : Option B) :
    app s b (inr j) = xor (s none) (pinned b j) := by
  cases j with
  | none => cases h : s none <;> simp [inr,app,pinned,h]
  | some _ => rfl

theorem xor_equal (a b c : Bool) : xor a b=xor a c ↔ b=c := by
  cases a <;> cases b <;> cases c <;> decide

variable (u v : E → Option A) (p r : H → Option B)
noncomputable def pinZ (p r : H → Option B) (t : H → ℝ) := ∑ b : Spins B,weight p r t (pinned b)
theorem weight_glue (w : E → ℝ) (t : H → ℝ) (s : Spins (Option A)) (b : Spins B) :
    weight (glue u p) (glue v r) (Sum.elim w t) (app s b) =
      weight u v w s * weight p r t (pinned b) := by
  simp [weight,glue,Fintype.prod_sum_type,left_spin,right_spin,bond,xor_equal]
theorem child_glue (w : E → ℝ) (t : H → ℝ) (s : Spins (Option A)) (b : Spins B) :
    child (glue u p) (glue v r) (Sum.elim w t) (app s b) =
      Sum.elim (child u v w s) (child p r t (pinned b)) := by
  funext e
  cases e <;> simp [glue,child,left_spin,right_spin,xor_equal]
theorem sum_app (f : Spins (Apex A B) → ℝ) :
    (∑ q,f q) = ∑ s : Spins (Option A), ∑ b : Spins B,f (app s b) := by
  calc
    _ = ∑ pair : Spins (Option A) × Spins B, f (decomp.symm pair) :=
      Fintype.sum_equiv decomp _ _ (by intro q; exact congrArg f (decomp.symm_apply_apply q).symm)
    _ = _ := by rw [Fintype.sum_prod_type]; rfl
theorem partition (w : E → ℝ) (t : H → ℝ) :
    Z (glue u p) (glue v r) (Sum.elim w t) = Z u v w * pinZ p r t := by
  unfold Z pinZ
  rw [sum_app,Finset.sum_mul]
  simp only [weight_glue,Finset.mul_sum]

noncomputable def pinProb (p r : H → Option B) (t : H → ℝ) (b : Spins B) :=
  weight p r t (pinned b) * pinZ p r (child p r t (pinned b)) / pinZ p r t ^ 2

theorem split (w : E → ℝ) (t : H → ℝ) (s : Spins (Option A)) (b : Spins B) :
    prob (glue u p) (glue v r) (Sum.elim w t) (app s b) =
       prob u v w s * pinProb p r t b := by
  simp [prob,pinProb,child_glue,weight_glue,partition,mul_pow,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]

theorem pinned_total (t : H → ℝ) (ht : ∀ h,0<t h) : (∑ b : Spins B,pinProb p r t b)=1 := by
  let f : Fin 0 → Option Unit := Fin.elim0
  let w : Fin 0 → ℝ := Fin.elim0
  have hw (e : Fin 0) : 0<w e := Fin.elim0 e
  have pos (e : Fin 0 ⊕ H) : 0<Sum.elim w t e := by cases e with
    | inl e => exact hw e
    | inr h => exact ht h
  have h := law_total (glue f p) (glue f r) (Sum.elim w t) pos
  rw [sum_app] at h
  simp only [split,←Finset.mul_sum,←Finset.sum_mul,law_total _ _ _ hw,one_mul] at h
  exact h

-- Arbitrary spin readouts on every refinement along the marked block.
noncomputable def path {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] (a c : I → V) :
    List (Spins V → ℝ) → (I → ℝ) → ℝ
  | [],_ => 1
  | f::fs,w => ∑ s : Spins V, f s * prob a c w s * path a c fs (child a c w s)

theorem marginal_path (fs : List (Spins (Option A) → ℝ)) (w : E → ℝ) (t : H → ℝ)
    (ht : ∀ h,0<t h) :
    path (glue u p) (glue v r) (fs.map (fun f s => f (s ∘ inl))) (Sum.elim w t) =
      path u v fs w := by
  induction fs generalizing w t with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.map_cons,path]
    rw [sum_app]
    apply Finset.sum_congr rfl
    intro s _
    have step (b : Spins B) :
        f (app s b ∘ inl) * prob (glue u p) (glue v r) (Sum.elim w t) (app s b) *
         path (glue u p) (glue v r) (fs.map fun g q => g (q ∘ inl))
          (child (glue u p) (glue v r) (Sum.elim w t) (app s b)) =
        (f s * prob u v w s * path u v fs (child u v w s)) * pinProb p r t b := by
      rw [child_glue,split,ih _ _ (child_pos p r t ht _)]
      rw [show app s b ∘ inl = s from funext (left_spin s b)]
      ring
    simp only [step,←Finset.mul_sum,pinned_total p r t ht,mul_one]

end Lobe130


