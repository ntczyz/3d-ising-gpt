import Slope168
open Gate165 Grid166 Grid167 Hyper167 Finset Real Classical
open scoped BigOperators
noncomputable section
namespace Slope168

def keep (n : ℕ) (b : Bool) := if n=0 then false else b
def visible (r : Tag) (a : Shift) : Shift :=
  (false,keep (h r.1 7 r.2) a.2.1,keep (h r.1 3 r.2) a.2.2.1,keep (h r.1 1 r.2) a.2.2.2)

theorem erase (r : Tag) (a : Shift) : charge r (visible r a) = charge r a := by
  have e (n : ℕ) (b : Bool) : spin (keep n b) * n = spin b * n := by
    unfold keep
    split
    · rename_i g
      simp [g]
    · rfl
  simp only [charge,visible,e]

def mix (a b c : Shift) : Shift :=
  (xor a.1 (xor b.1 c.1),xor a.2.1 (xor b.2.1 c.2.1),
   xor a.2.2.1 (xor b.2.2.1 c.2.2.1),xor a.2.2.2 (xor b.2.2.2 c.2.2.2))

theorem move_mix (s : State Port) (a b c : Bool) (x y z : State Port) :
    move s (xor a (xor b c)) (xorState x (xorState y z)) =
      xorState (move s a x) (xorState (move s b y) (move s c z)) := by
  have e : ∀ a b c u v w s : Bool,
      xor (xor u (xor v w)) (s && xor a (xor b c)) =
      xor (xor u (s && a)) (xor (xor v (s && b)) (xor w (s && c))) := by decide
  funext i
  simp only [read_bit,xorState]
  exact e _ _ _ _ _ _ _

theorem code_mix (r : Tag) (a b c : Shift) :
    code (r,mix a b c) = xorState (code (r,a)) (xorState (code (r,b)) (code (r,c))) := by
  have e : xorState (mask r) (xorState (mask r) (mask r)) = mask r := undo _ _
  simp only [code,mix,mask] at e ⊢
  simp only [←move_mix,e]

theorem visible_mix (r : Tag) (a b c : Shift) :
    visible r (mix a b c) = mix (visible r a) (visible r b) (visible r c) := by
  have e (n : ℕ) (u v w : Bool) :
      keep n (xor u (xor v w)) = xor (keep n u) (xor (keep n v) (keep n w)) := by
    unfold keep
    split <;> rfl
  simp only [mix,visible,e]
  rfl

theorem mix_cancel (a b : Shift) : mix a b b = a := by simp [mix]
theorem mix_twice (a b c : Shift) : mix b a (mix a b c) = c := by
  have e : ∀ x y z : Bool,xor y (xor x (xor x (xor y z))) = z := by decide
  simp [mix,e]

variable {B V : Type} [Fintype B] [Fintype V] [DecidableEq V]

def view (r : B → Tag) (a : B → Shift) := fun b => visible (r b) (a b)
def patterns (L : Layout B V) (r : B → Tag) := (matching L r).image (view r)
def group (L : Layout B V) (r : B → Tag) (v : B → Shift) :=
  (matching L r).filter (fun a => view r a=v)

def swap (a b c : B → Shift) := fun i => mix (a i) (b i) (c i)

theorem swap_ok {L : Layout B V} {r : B → Tag} {a b c : B → Shift}
    (ha : a ∈ matching L r) (hb : b ∈ matching L r) (hc : c ∈ matching L r) :
    swap a b c ∈ matching L r := by
  have e (x : State V) : boundary L (lift r (swap a b c)) x =
      boundary L (lift r a) x * (boundary L (lift r b) x * boundary L (lift r c) x) := by
    rw [boundary,boundary,boundary,boundary,←prod_mul_distrib,←prod_mul_distrib]
    refine prod_congr rfl (fun i _ => ?_)
    simp only [lift,swap,code_mix]
    rw [chi_sym,chi_xor,chi_xor,chi_sym _ (code (r i,a i)),chi_sym _ (code (r i,b i)),
      chi_sym _ (code (r i,c i))]
  refine mem_filter.mpr ⟨mem_univ _,fun x => ?_⟩
  rw [e,(mem_filter.mp ha).2 x,(mem_filter.mp hb).2 x,(mem_filter.mp hc).2 x,one_mul,one_mul]

theorem swap_group {L : Layout B V} {r : B → Tag} {a b c : B → Shift}
    (ha : a ∈ matching L r) (hb : b ∈ matching L r)
    (hc : c ∈ group L r (view r b)) : swap a b c ∈ group L r (view r a) := by
  obtain ⟨q,u⟩ := mem_filter.mp hc
  refine mem_filter.mpr ⟨swap_ok ha hb q,funext (fun i => ?_)⟩
  change visible (r i) (mix (a i) (b i) (c i)) = visible (r i) (a i)
  have g : visible (r i) (c i) = visible (r i) (b i) := congrFun u i
  rw [visible_mix,g,mix_cancel]

theorem equal_card {L : Layout B V} {r : B → Tag} {v w : B → Shift}
    (hv : v ∈ patterns L r) (hw : w ∈ patterns L r) :
    (group L r v).card = (group L r w).card := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
  apply card_bij' (fun c _ => swap b a c) (fun c _ => swap a b c)
  · exact fun _ => swap_group hb ha
  · exact fun _ => swap_group ha hb
  all_goals exact fun c _ => funext (fun i => mix_twice _ _ _)

theorem grouped (K : ℝ) (L : Layout B V) (r : B → Tag) {u : B → Shift}
    (hu : u ∈ patterns L r) :
    columnZ K L r = ((group L r u).card : ℝ) *
      ∑ v ∈ patterns L r,exp (K * ∑ b,charge (r b) (v b)) := by
  have m : ∀ a ∈ matching L r,view r a ∈ patterns L r :=
    fun a h => mem_image.mpr ⟨a,h,rfl⟩
  rw [columnZ,←sum_fiberwise_of_maps_to m,mul_sum]
  refine sum_congr rfl (fun v hv => ?_)
  have e (a : B → Shift) (ha : a ∈ group L r v) :
      exp (K * ∑ b,charge (r b) (a b)) = exp (K * ∑ b,charge (r b) (v b)) := by
    rw [←(mem_filter.mp ha).2]
    simp only [view,erase]
  change (∑ a ∈ group L r v,exp (K * ∑ b,charge (r b) (a b))) = _
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul,equal_card hv hu]

theorem match_card (L : Layout B V) {r : B → Tag}
    (q : survives L mask r) (w : Fintype.card V=4*Fintype.card B) :
    ((matching L r).card : ℝ) = (kernel (record L)).card := by
  have c := match_count L r
  rw [if_pos q,w,pow_mul,show (2:ℝ)^4=16 by norm_num,mul_comm] at c
  exact mul_left_cancel₀ (show (16:ℝ)^Fintype.card B≠0 by positivity) c

theorem sparse_column (K : ℝ) (L : Layout B V) {r : B → Tag}
    (q : survives L mask r) (w : Fintype.card V=4*Fintype.card B) :
    ((patterns L r).card : ℝ) * (∑ l ∈ words L,value K L l r) =
      ∑ v ∈ patterns L r,exp (K * ∑ b,charge (r b) (v b)) := by
  obtain ⟨a,ha⟩ := (can_lift L r).mp q
  have hu : view r a ∈ patterns L r :=
    mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩
  have c := grouped 0 L r hu
  simp only [columnZ,zero_mul,exp_zero,sum_const,nsmul_eq_mul,mul_one,match_card L q w] at c
  have u := card_pos.mpr (has_origin L)
  apply mul_right_cancel₀ (show ((kernel (record L)).card : ℝ) ≠ 0 by positivity)
  rw [mul_assoc,from_column K L q w,grouped K L r hu,c]
  ring

#print axioms erase
#print axioms code_mix
#print axioms swap_ok
#print axioms equal_card
#print axioms grouped
#print axioms sparse_column
end Slope168
