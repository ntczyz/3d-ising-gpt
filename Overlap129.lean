import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Pi

namespace Overlap129
open scoped BigOperators
variable {V E F : Type} [Fintype V] [DecidableEq V] [Fintype E] [Field F]
abbrev Spins (V : Type) := V → Bool
def flip (s q : Spins V) : Spins V := fun i => xor (s i) (q i)
def bij (s : Spins V) : Spins V ≃ Spins V where
  toFun := flip s
  invFun := flip s
  left_inv q := by funext i; cases h : s i <;> cases k : q i <;> simp [flip,h,k]
  right_inv q := by funext i; cases h : s i <;> cases k : q i <;> simp [flip,h,k]

def bond (w : F) (a b : Bool) := if a=b then 1 else w
def weight (u v : E → V) (w : E → F) (s : Spins V) := ∏ e, bond (w e) (s (u e)) (s (v e))
def child (u v : E → V) (w : E → F) (q : Spins V) (e : E) :=
  if q (u e)=q (v e) then w e ^ 2 else 1

theorem pair_bond (w : F) (s t a b : Bool) :
    bond w s t * bond w (xor s a) (xor t b) =
      bond w a b * bond (if a=b then w^2 else 1) s t := by
  cases s <;> cases t <;> cases a <;> cases b <;> simp [bond,pow_two]

theorem pair_weight (u v : E → V) (w : E → F) (s q : Spins V) :
    weight u v w s * weight u v w (flip s q) =
    weight u v w q * weight u v (child u v w q) s := by
  unfold weight
  rw [←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun _ _ => pair_bond _ _ _ _ _)

def chi : List V → Spins V → F
  | [], _ => 1
  | i::xs, s => (if s i then -1 else 1)*chi xs s

theorem chi_pair (xs : List V) (s q : Spins V) :
    chi xs s * chi xs (flip s q) = (chi xs q : F) := by
  induction xs with
  | nil => simp [chi]
  | cons i xs ih =>
    cases hs : s i <;> cases hq : q i <;> simp [chi,flip,hs,hq] at * <;> exact ih

def Z (u v : E → V) (w : E → F) := ∑ s : Spins V, weight u v w s
def source (u v : E → V) (w : E → F) (xs : List V) :=
  ∑ s : Spins V, chi xs s * weight u v w s

theorem full_source (u v : E → V) (w : E → F) (xs : List V) :
    (source u v w xs)^2 =
    ∑ q : Spins V, chi xs q * weight u v w q * Z u v (child u v w q) := by
  classical
  unfold source Z
  rw [pow_two,Finset.sum_mul]
  simp only [Finset.mul_sum]
  calc
    _ = ∑ s : Spins V, ∑ q : Spins V, chi xs q * weight u v w q * weight u v (child u v w q) s := by
      apply Finset.sum_congr rfl
      intro s _
      symm
      apply Fintype.sum_equiv (bij s)
      intro q
      change _ = (chi xs s * weight u v w s) * (chi xs (flip s q) * weight u v w (flip s q))
      rw [mul_assoc,←chi_pair xs s q,←pair_weight u v w s q]
      ring
    _ = _ := Finset.sum_comm

theorem full_Z (u v : E → V) (w : E → F) :
    Z u v w ^ 2 = ∑ q : Spins V, weight u v w q * Z u v (child u v w q) := by
  simpa [source,chi,Z] using full_source u v w []
-- Keep only the first copy's source. The child now carries the same observable.
theorem single_source (u v : E → V) (w : E → F) (xs : List V) :
    source u v w xs * Z u v w =
    ∑ q : Spins V, weight u v w q * source u v (child u v w q) xs := by
  classical
  unfold source Z
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  calc
    _ = ∑ s : Spins V, ∑ q : Spins V,
          weight u v w q*(chi xs s * weight u v (child u v w q) s) := by
      apply Finset.sum_congr rfl
      intro s _
      symm
      apply Fintype.sum_equiv (bij s)
      intro q
      change _ = (chi xs s*weight u v w s)*weight u v w (flip s q)
      rw [mul_assoc, pair_weight]
      ring
    _ = _ := Finset.sum_comm

theorem child_sym (u v : E → V) (w : E → F) (s q : Spins V) :
    weight u v (child u v w q) (flip q s) = weight u v (child u v w q) s := by
  apply Finset.prod_congr rfl
  intro e _
  dsimp [bond,child,flip]
  cases q (u e) <;> cases q (v e) <;> cases s (u e) <;> cases s (v e) <;> simp

theorem pair_vanish (u v : E → V) (w : E → ℝ) (i j : V) (q : Spins V) (h : q i ≠ q j) :
    source u v (child u v w q) [i,j]=0 := by
  have sign (s : Spins V) : chi [i,j] (flip q s) = -(chi [i,j] s : ℝ) := by
    have localSign (a b x y : Bool) (h' : a≠b) :
        ((if xor a x then -1 else 1):ℝ)*(if xor b y then -1 else 1) =
          -((if x then -1 else 1)*(if y then -1 else 1)) := by
      cases a <;> cases b <;> cases x <;> cases y <;> norm_num at *
    simpa [chi,flip] using localSign (q i) (q j) (s i) (s j) h
  have eqn : source u v (child u v w q) [i,j] = -source u v (child u v w q) [i,j] := by
    unfold source
    rw [← Finset.sum_neg_distrib]
    apply Fintype.sum_equiv (bij q)
    intro s
    change _ = -(chi [i,j] (flip q s)*weight u v (child u v w q) (flip q s))
    rw [sign,child_sym]
    ring
  linarith

def splitSpin {L R : Type} : Spins (L ⊕ R) ≃ (Spins L × Spins R) where
  toFun s := (fun i => s (.inl i),fun j => s (.inr j))
  invFun p := Sum.elim p.1 p.2
  left_inv s := by funext x; cases x <;> rfl
  right_inv p := by cases p; rfl

theorem split_sum {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (A : Spins L → F) (B : Spins R → F) :
    (∑ s : Spins (L ⊕ R), A (fun i => s (.inl i))*B (fun j => s (.inr j))) =
    (∑ s, A s)*(∑ t, B t) := by
  calc
    _ = ∑ p : Spins L × Spins R, A p.1*B p.2 :=
      Fintype.sum_equiv splitSpin _ _ (by intro s; rfl)
    _ = _ := by rw [Fintype.sum_prod_type,Finset.sum_mul]; simp only [Finset.mul_sum]

noncomputable def equalMass (u v : E → V) (w : E → ℝ) (i j : V) :=
  ∑ s : Spins V, if s i=s j then weight u v w s else 0
noncomputable def diffMass (u v : E → V) (w : E → ℝ) (i j : V) :=
  ∑ s : Spins V, if s i=s j then 0 else weight u v w s

theorem two_masses (u v : E → V) (w : E → ℝ) (i j : V) :
    Z u v w = equalMass u v w i j + diffMass u v w i j ∧
    source u v w [i,j] = equalMass u v w i j - diffMass u v w i j := by
  unfold Z source equalMass diffMass
  rw [←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  constructor <;> apply Finset.sum_congr rfl <;> intro s _
  · by_cases h : s i=s j <;> simp [h]
  · cases h : s i <;> cases k : s j <;> simp [chi,h,k]

noncomputable def splitOnly (u v : E → V) (w : E → ℝ) (i j : V) :=
  ∑ q : Spins V, if q i=q j then 0 else weight u v w q * Z u v (child u v w q)

theorem proper_split (u v : E → V) (w : E → ℝ) (i j : V) :
    2 * equalMass u v w i j * diffMass u v w i j = splitOnly u v w i j := by
  have h0 := full_Z u v w
  have h1 := full_source u v w [i,j]
  have hm := two_masses u v w i j
  rw [hm.1] at h0
  rw [hm.2] at h1
  have h2 : (∑ q : Spins V, weight u v w q * Z u v (child u v w q)) -
      (∑ q : Spins V, chi [i,j] q * weight u v w q * Z u v (child u v w q)) =
      2 * splitOnly u v w i j := by
    unfold splitOnly
    rw [←Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    cases h : q i <;> cases k : q j <;> simp [chi,h,k] <;> ring
  rw [←h0,←h1] at h2
  linarith only [h2]

theorem smaller_Z (u v : E → V) (w : E → ℝ) (i j : V)
    (h : equalMass u v w i j ≠ 0) :
    Z u v w = equalMass u v w i j + splitOnly u v w i j/(2*equalMass u v w i j) := by
  rw [(two_masses u v w i j).1, ←proper_split]
  field_simp

def merge (i : V) : Option V → V
  | none => i
  | some j => j

def unpin : Spins (Option V) ≃ (Spins V × Bool) where
  toFun s := (fun j => s (some j),s none)
  invFun p := fun o => o.elim p.2 p.1
  left_inv s := by funext o; cases o <;> rfl
  right_inv p := by cases p; rfl

theorem quotient (u v : E → Option V) (w : E → ℝ) (i : V) :
    equalMass u v w none (some i) = Z (merge i ∘ u) (merge i ∘ v) w := by
  unfold equalMass Z
  calc
    _ = ∑ p : Spins V × Bool, if p.2=p.1 i then weight u v w (unpin.symm p) else 0 := by
      apply Fintype.sum_equiv unpin
      intro s
      rw [Equiv.symm_apply_apply]; rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro s _
      simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
      apply Finset.prod_congr rfl
      intro e _
      cases h : u e <;> cases k : v e <;> simp [unpin,merge,h,k]

noncomputable def prob (u v : E → V) (w : E → ℝ) (q : Spins V) :=
  weight u v w q * Z u v (child u v w q) / Z u v w ^ 2
noncomputable def corr (u v : E → V) (w : E → ℝ) (i j : V) :=
  source u v w [i,j] / Z u v w

theorem zpos (u v : E → V) (w : E → ℝ) (hw : ∀ e,0<w e) : 0<Z u v w := by
  apply Finset.sum_pos
  · intro s _
    exact Finset.prod_pos (fun e _ => by unfold bond; split <;> simp_all)
  · exact ⟨fun _ => false,Finset.mem_univ _⟩

theorem child_pos (u v : E → V) (w : E → ℝ) (hw : ∀ e,0<w e) (q : Spins V) (e : E) :
    0<child u v w q e := by unfold child; split; exact pow_pos (hw e) _; norm_num

theorem law_total (u v : E → V) (w : E → ℝ) (hw : ∀ e,0<w e) :
    (∑ q : Spins V,prob u v w q)=1 := by
  simp only [prob,←Finset.sum_div,←full_Z]
  exact div_self (pow_ne_zero _ (zpos u v w hw).ne')

theorem harmonic (u v : E → V) (w : E → ℝ) (hw : ∀ e,0<w e) (i j : V) :
    corr u v w i j = ∑ q : Spins V,
      if q i=q j then prob u v w q*corr u v (child u v w q) i j else 0 := by
  have hz := (zpos u v w hw).ne'
  have h : (∑ q : Spins V, weight u v w q * source u v (child u v w q) [i,j] / Z u v w ^ 2)
      = corr u v w i j := by
    rw [←Finset.sum_div,←single_source]
    unfold corr
    field_simp; ring
  rw [←h]
  apply Finset.sum_congr rfl
  intro q _
  by_cases eqn : q i=q j
  · rw [if_pos eqn]; unfold prob corr
    have hz' := (zpos u v _ (child_pos u v w hw q)).ne'
    field_simp; ring
  · rw [if_neg eqn,pair_vanish _ _ _ _ _ _ eqn]; ring

theorem keep_probability (u v : E → V) (w : E → ℝ) (hw : ∀ e,0<w e) (i j : V) :
    (∑ q : Spins V, if q i=q j then prob u v w q else 0) = (1+(corr u v w i j)^2)/2 := by
  have sq : (∑ q : Spins V,chi [i,j] q * prob u v w q) = (corr u v w i j)^2 := by
    simp only [prob,←mul_div_assoc,←mul_assoc,←Finset.sum_div,←full_source,corr,div_pow]
  have both := Finset.sum_add_distrib (s:=Finset.univ)
    (f:=fun q : Spins V => prob u v w q) (g:=fun q => chi [i,j] q * prob u v w q)
  rw [law_total _ _ _ hw,sq] at both
  have point (q : Spins V) : prob u v w q+chi [i,j] q*prob u v w q =
      2*(if q i=q j then prob u v w q else 0) := by
    cases h : q i <;> cases k : q j <;> simp [h,k,chi] <;> ring
  simp_rw [point] at both
  rw [←Finset.mul_sum] at both
  linarith only [both]
end Overlap129












