import Bridge155History
import Bridge155Weighted
import Bridge155Core
open scoped Matrix BigOperators
open Finset Tile148 Contact154 Pauli149 Bridge155 Channel154
noncomputable section
namespace Corner155
variable {I : Type*} [Fintype I] [DecidableEq I] {H n : ℕ}
local notation "U" => Config I
local notation "J" => Config (Site I H)

def readEnd (h : Line U (H+2) → ℝ) (b : U) (x : J) :=
  h (Fin.cons b ((stackEquiv I H).symm x))

def lastWord (t : ℝ) (E F : Finset (I×I)) (u : Line U (H+1)) (v : Line U (n+1))
    (h : Line U (H+2) → ℝ) :=
  (Channel154.word (attach t E (slab H F) (face H)) (n+1) v *ᵥ
    readEnd h (v (Fin.last n))) (stack u)

theorem last_step (t : ℝ) (E F : Finset (I×I)) (u : Line U (H+1)) (v : Line U (n+2))
    (h : Line U (H+2) → ℝ) :
    lastWord t E F u v h =
      ∑ a : Line U (H+1),attach t E (slab H F) (face H) (v 0) (stack u) (stack a) *
        lastWord t E F a (Fin.tail v) h := by
  rw [lastWord,Channel154.word,←Matrix.mulVec_mulVec,Matrix.mulVec,Matrix.dotProduct,
    ←Equiv.sum_comp (stackEquiv I H)]
  rfl

theorem last_grid (t : ℝ) (E F : Finset (I×I)) (u : Line U (H+1)) (v : Line U (n+1))
    (h : Line U (H+2) → ℝ) :
    lastWord t E F u v h = Bridge155.scale t E (H+1) v * Bridge155.weighted (plane t F) (V t) u v h := by
  induction n generalizing u with
  | zero =>
    rw [lastWord,Channel154.word,Channel154.word,mul_one,Matrix.mulVec,Matrix.dotProduct,
      ←Equiv.sum_comp (stackEquiv I H),weighted_first,scale_succ,mul_sum]
    refine sum_congr rfl (fun a _ => ?_)
    change attach t E (slab H F) (face H) (v 0) (stack u) (stack a) *
      h (Fin.cons (v 0) a) = _
    rw [attach_row]
    simp [Bridge155.scale,mul_assoc]
  | succ n ih =>
    rw [last_step,weighted_succ,scale_succ,mul_sum]
    refine sum_congr rfl (fun a _ => ?_)
    rw [attach_row,ih]
    ring

def LastFree {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (A : X → Mirror150.Sq Y) (h : X → Y → ℝ) (n : ℕ) : Prop :=
  ∀ c : Line X (n+1) → ℝ, (∑ v,c v • (Channel154.word A (n+1) v *ᵥ h (v (Fin.last n))))=0 →
    ∀ v,c v=0

theorem to_last_free {t : ℝ} (ht : 0<t) (lt : t<1) (E F : Finset (I×I))
    (h : Line U (H+2) → ℝ)
    (p : Full (fun u v : Line U (H+1) => Bridge155.weighted (plane t F) (V t) u v h)) :
    LastFree (attach t E (slab H F) (face H)) (readEnd h) H := by
  intro c e v
  apply (mul_eq_zero.mp (p (fun w => Bridge155.scale t E (H+1) w * c w) ?_ v)).resolve_left
    (scale_ne ht lt _ _ _)
  intro u
  have k := congrFun e (stack u)
  rw [Finset.sum_apply,Pi.zero_apply] at k
  refine Eq.trans (sum_congr rfl (fun w _ => ?_)) k
  change _ = c w * lastWord t E F u w h
  rw [last_grid]
  ring

#print axioms last_grid
#print axioms to_last_free
end Corner155
