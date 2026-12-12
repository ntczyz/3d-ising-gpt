import Fold164Route
open Finset Classical Fold160 Fold161 Fold162 Fold163 Bridge160
open scoped BigOperators
noncomputable section
namespace Fold164
variable {n : ℕ}

theorem fixed_min {p : ArrayC n} (f : noField p) : 2 ≤ (fixed (both p)).card := by
  let g : Bool → Tile148.Config (Node n) := fun b _ => b
  have inj : Function.Injective g := fun _ _ h => congrFun h (fun _ => false)
  rw [←Fintype.card_bool,←card_univ,←card_image_of_injective _ inj]
  apply card_le_card
  intro x q
  obtain ⟨b,_,rfl⟩ := mem_image.mp q
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rintro ⟨v,_|i⟩ h
  · exact (f _ (mem_filter.mp h).2).elim
  · exact (agrees b b).mpr rfl

theorem base_lower {p : ArrayC (n+1)} (o : oriented p) (h : positive p) (a : passes p)
    (f : noField p) {m : ℕ} (l : m ≤ (both p).card) :
    (2:ℝ)^(m+2) ≤ (leaves (n+1) p : ℝ) * 2^(3*2^n) := by
  have r := rank_bound o h a f
  have k := Fold161.count (both p)
  have z := mul_le_mul_of_nonneg_right r (show (0:ℝ)≤2^Fintype.card (Node (n+1)) by positivity)
  rw [mul_assoc,total,k,mul_assoc,←pow_add] at z
  have j : 2^n+Fintype.card (Node (n+1)) = 3*2^n := by
    simp only [Node,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,pow_succ]
    omega
  rw [j] at z
  refine le_trans ?_ z
  rw [pow_add,mul_comm,show (2:ℝ)^2=2*2 by norm_num,mul_assoc]
  have x : (2:ℝ)≤(fixed (both p)).card := by exact_mod_cast fixed_min f
  exact mul_le_mul_of_nonneg_left (mul_le_mul x (pow_le_pow_right (by norm_num) l)
    (by positivity) (by positivity)) (by norm_num)

theorem real_noField {a b c p q r : ℕ} (ha : a≤2^p) (hb : b≤2^q) (hc : c≤2^r) (K : ℝ) :
    noField (merge (Fold160.init ha hb hc K)) := by
  intro v
  have z : (v,none) ∉ univ.image (slot ha hb hc) := by
    intro m
    obtain ⟨e,_,j⟩ := mem_image.mp m
    exact Option.noConfusion (congrArg Prod.snd j)
  have i : Fold160.init ha hb hc K (v,none)=(1,0) := if_neg z
  simp [merge,forwardPart,reversePart,ahead,back,i,Fold160.mul,rich]

theorem boxes_lower {a b c p q r : ℕ} (ha : a≤2^p) (hb : b≤2^q) (hc : c≤2^r)
    (bits : p+(q+r)=n+1) {K : ℝ} (k : K ≠ 0) :
    (2:ℝ)^(Fintype.card (Bond a b c)+2) ≤
      (leaves (p+(q+r)) (Fold160.init ha hb hc |K|) : ℝ) * 2^(3*2^n) := by
  have d {j : ℕ} (P : ArrayC j) (x : j=n+1) (h : positive P) (g : passes P)
      (f : noField (merge P)) (l : Fintype.card (Bond a b c) ≤ (both (merge P)).card) :
      (2:ℝ)^(Fintype.card (Bond a b c)+2) ≤ (leaves j P:ℝ)*2^(3*2^n) := by
    subst j
    have z := base_lower (merge_ok P) (nn_merge h) (merged_pass h g) f l
    have u : leaves (n+1) (merge P)=leaves (n+1) P := by
      rw [leaves,leaves]
      simp only [survivors,child,idem (merge_ok P)]
    rwa [u] at z
  exact d _ bits (physical_nn ha hb hc (abs_nonneg K)) (initial_pass ha hb hc (abs_nonneg K))
    (real_noField ha hb hc _) (full_size ha hb hc (abs_pos.mpr k))

#print axioms base_lower
#print axioms boxes_lower
end Fold164
