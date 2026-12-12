import Words155Geometry
open Finset Mirror150 Bridge155 Flip155
open scoped Matrix BigOperators
noncomputable section
namespace Words155
variable {X : Type*} [Fintype X] [DecidableEq X]
variable {D : X → ℝ} {V G : Sq X} {n : ℕ}
local notation "L" => Line X

def evenView (f : L (2*n) → ℝ) : Sq (L n) :=
  fun x y => f (duo (turn x) (turn y))

def oddView (f : L (2*n+1) → ℝ) (c : X) : Sq (L n) :=
  fun x y => f (zip (turn x) c (turn y))

theorem congrue_entry (B H : Sq X) (x y : X) :
    congrue B H x y = ∑ a,∑ d, B x a * H a d * B y d := by
  simp only [congrue,Matrix.mul_apply,Matrix.transpose_apply,sum_mul]
  rw [sum_comm]

theorem even_map_entry (g : ∀ i j,V i j = ∑ k,G k i * G k j) (H : Sq (L (n+1)))
    (x y : L (n+1)) : evenMap D V G n H x y =
    ∑ a,∑ d, (strip D V (n+1) x a * V (a 0) (d 0) * strip D V (n+1) y d) * H a d := by
  simp only [evenMap,one_smul,Matrix.sum_apply,congrue_entry,dressed]
  rw [sum_comm]
  refine sum_congr rfl (fun a _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun d _ => ?_)
  rw [g]
  simp only [mul_sum,sum_mul]
  exact sum_congr rfl (fun _ _ => by ring)

theorem odd_map_entry (F : X → Sq (L n)) (x y : L n) (c : X) :
    oddMap D V n F c x y =
    ∑ a,∑ b,∑ d, (touch D V n b x a * (D b * V c b) * touch D V n b y d) * F b a d := by
  simp only [oddMap,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,congrue_entry,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ =>
    sum_congr rfl (fun _ _ => by ring)))

theorem even_action (sym : ∀ i j,V i j=V j i) (g : ∀ i j,V i j = ∑ k,G k i * G k j)
    (f : L (2*(n+1)) → ℝ) :
    evenView (strip D V (2*(n+1)) *ᵥ f) = evenMap D V G n (evenView f) := by
  ext x y
  rw [even_map_entry g]
  change (∑ a,strip D V (2*(n+1)) (duo (turn x) (turn y)) a*f a) = _
  rw [duo_sum,turn_sum]
  refine sum_congr rfl (fun a _ => ?_)
  rw [turn_sum]
  refine sum_congr rfl (fun d _ => ?_)
  rw [even_entry sym]
  rfl

theorem odd_action (sym : ∀ i j,V i j=V j i) (f : L (2*n+1) → ℝ) (c : X) :
    oddView (strip D V (2*n+1) *ᵥ f) c = oddMap D V n (oddView f) c := by
  ext x y
  rw [odd_map_entry]
  change (∑ a,strip D V (2*n+1) (zip (turn x) c (turn y)) a*f a) = _
  rw [zip_sum,turn_sum]
  refine sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => ?_))
  rw [turn_sum]
  refine sum_congr rfl (fun d _ => ?_)
  rw [odd_entry sym]
  rfl

theorem turn_spd {H : Sq (L n)} (p : SPD H) :
    SPD (fun x y => H (turn x) (turn y)) := by
  constructor
  · ext x y
    exact congrArg (fun A : Sq (L n) => A (turn x) (turn y)) p.1
  · intro v nv
    have a : (fun x => v (turn x)) ≠ 0 := by
      intro e
      exact nv (funext (fun i => by simpa only [turn_turn,Pi.zero_apply] using congrFun e (turn i)))
    have b := p.2 _ a
    convert b using 1
    simp only [form,Matrix.mulVec,Matrix.dotProduct]
    rw [turn_sum]
    refine sum_congr rfl (fun x _ => ?_)
    rw [turn_sum]
    simp only [turn_turn]

#print axioms even_action
#print axioms odd_action
#print axioms turn_spd
end Words155
