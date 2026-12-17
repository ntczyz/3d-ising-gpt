import Gain221
set_option autoImplicit false
namespace Interval221

-- Every step has two attainable endpoints, and a bounded gap.
inductive Grid (S : ℝ→Prop) (δ : ℝ) : ℝ→ℝ→Prop
 | step {a b : ℝ} (l : S a) (r : S b) (p : a≤b) (w : b-a≤δ) : Grid S δ a b
 | join {a b c : ℝ} (left : Grid S δ a b) (right : Grid S δ b c) : Grid S δ a c

variable {S : ℝ→Prop} {δ a b : ℝ}

theorem Grid.ordered (g : Grid S δ a b) : a≤b := by
  induction g with
  | step _ _ p _ => exact p
  | join _ _ l r => exact le_trans l r

theorem Grid.endpoints (g : Grid S δ a b) : S a ∧ S b := by
  induction g with
  | step l r _ _ => exact ⟨l,r⟩
  | join _ _ l r => exact ⟨l.1,r.2⟩

theorem Grid.map (g : Grid S δ a b) (f : ℝ→ℝ) (T : ℝ→Prop) (r : ℝ) (s : 0≤r)
    (w : ∀x,a≤x→x≤b→S x→T (f x))
    (h : ∀x y,a≤x→x≤y→y≤b→0≤f y-f x ∧ f y-f x≤r*(y-x)) :
    Grid T (r*δ) (f a) (f b) := by
  induction g with
  | @step x y l p k d =>
    obtain ⟨v,z⟩ := h x y le_rfl k le_rfl
    exact .step (w x le_rfl k l) (w y k le_rfl p) (sub_nonneg.mp v)
      (le_trans z (mul_le_mul_of_nonneg_left d s))
  | @join x y z l p k i =>
    exact .join
      (k (fun _ u v=>w _ u (le_trans v p.ordered))
         (fun _ _ d e j=>h _ _ d e (le_trans j p.ordered)))
      (i (fun _ u v=>w _ (le_trans l.ordered u) v)
         (fun _ _ d e j=>h _ _ (le_trans l.ordered d) e j))

def loose (S : ℝ→Prop) (e : ℝ) : Prop :=
  ∃a b d:ℝ,0≤a ∧ a<b ∧ b≤1 ∧ Grid S d a b ∧ d≤e*(b-a)

#print axioms Grid.ordered
#print axioms Grid.endpoints
#print axioms Grid.map
end Interval221
