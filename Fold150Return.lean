import ReturnTest150
open Finset Mirror150 Tile148 Pauli149 IsingPair150 Return150
open scoped Matrix BigOperators
noncomputable section
namespace Fold150Return

def stepBound (δ L : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => L * (1-δ+δ*(min 1 (stepBound δ L n)))

variable {J : Type*} [Fintype J] [DecidableEq J]
variable {K : Sq J} {s p : J → Bool} {h : J → ℝ} {δ L : ℝ}

theorem bound_nonneg (lo : 0≤δ) (hi : δ≤1) (hl : 0≤L) (n : ℕ) :
    0 ≤ stepBound δ L n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [stepBound]
    exact mul_nonneg hl (add_nonneg (sub_nonneg.mpr hi)
      (mul_nonneg lo (le_min zero_le_one ih)))

theorem mix_lower (x y z v u : ℝ) (a : x+y=z)
    (hit : (1-δ)*z ≤ x) (tail : u*y ≤ v) (hu : u≤1) :
    (1-δ+δ*u)*z ≤ x+v := by
  nlinarith only [tail,mul_le_mul_of_nonneg_left hit (sub_nonneg.mpr hu),
    congrArg (fun w => u*w) a]

theorem visit_bound (nn : Positive K) (supp : Supported K s)
    (hv : ∀ i, 0 ≤ h i) (big : Minor K s h L) (hl : 0≤L)
    (hit : Hit K p h δ) (lo : 0≤δ) (hi : δ≤1)
    (n : ℕ) (i : J) (si : s i=true) :
    stepBound δ L n*h i ≤ (visit K p n *ᵥ h) i := by
  induction n generalizing i with
  | zero => simp [stepBound,visit]
  | succ n ih =>
    let u := min 1 (stepBound δ L n)
    have aux (j : J) (sj : s j=true) :
        (u • h) j ≤ (visit K p n *ᵥ h) j :=
      (mul_le_mul_of_nonneg_right (min_le_right ..) (hv j)).trans (ih j sj)
    have tail := subst_le (u:=u • h) (v:=visit K p n *ᵥ h) (positive_mul nn (positive_gate (off p))) (right_off supp p) aux i
    simp only [Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul] at tail
    have uu : 0≤u := le_min zero_le_one (bound_nonneg lo hi hl n)
    have factor := add_nonneg (sub_nonneg.mpr hi) (mul_nonneg lo uu)
    rw [stepBound,mul_comm L,mul_assoc,step_vec,Pi.add_apply]
    refine (mul_le_mul_of_nonneg_left (big i si) factor).trans ?_
    exact mix_lower _ _ _ _ u (congrFun (head K p h) i) (hit i) tail (min_le_left ..)

theorem cut_bound (nn : Positive K) (supp : Supported K s)
    (hv : ∀ i, 0 ≤ h i) (big : Minor K s h L) (hl : 0≤L)
    (hit : Hit K p h δ) (lo : 0≤δ) (hi : δ≤1) (n : ℕ) :
    Minor (cut K p n) (fun i => s i && p i) h (stepBound δ L n) := by
  intro i si
  obtain ⟨hs,hp⟩ := Bool.and_eq_true _ _ |>.mp si
  rw [apply_cut,if_pos hp]
  exact visit_bound nn supp hv big hl hit lo hi n i hs

theorem saturate (n : ℕ) (h : 1 ≤ stepBound δ L n) :
    stepBound δ L (n+1)=L := by
  rw [stepBound,min_eq_left h,mul_one,sub_add_cancel,mul_one]

def chainBound (R : ℕ) (δ : ℝ) (L : ℝ) : ℕ → ℝ
  | 0 => L
  | m+1 => chainBound R δ (stepBound δ L R) m

theorem chain_constant (n m : ℕ) (h : 1 ≤ stepBound δ L n) :
    chainBound (n+1) δ L m=L := by
  induction m with
  | zero => rfl
  | succ m ih => rw [chainBound,saturate n h,ih]

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {M : Sq (Config I)} {keep : Config I → Bool} {v : Config I → ℝ} {c : ℝ}

theorem minor_chain (R : ℕ) (hl : 0≤L)
    (l : List I) (distinct : l.Nodup)
    (stable : ∀ i ∈ l, Stable M (changeAt i) c)
    (hb : ∀ i ∈ l, ∀ x, v x ≤ c * v (changeAt i x))
    (supp : Supported M keep) (hv : ∀ x, 0≤v x) (big : Minor M keep v L) :
    Minor (process R M l) (passed keep l) v (chainBound R (delta c) L l.length) := by
  induction l generalizing M keep L with
  | nil => exact big
  | cons i l ih =>
    obtain ⟨notin,rest⟩ := List.nodup_cons.mp distinct
    have si := stable i (by simp)
    have hit : Hit M (pin i) v (delta c) := by
      intro x
      rw [Return150.delta,sub_sub_cancel]
      exact si.hit (change_twice i) (pin_self i) hv (hb i (by simp)) x
    obtain ⟨lo,hi⟩ := range_delta c
    have low := cut_bound si.pos supp hv big hl hit lo hi.le R
    have next (j : I) (hj : j ∈ l) : Stable (cut M (pin i) R) (changeAt j) c := by
      have ne : j ≠ i := fun e => notin (e ▸ hj)
      rw [cut_sum]
      exact (stable j (List.mem_cons_of_mem _ hj)).truncation (pin_other ne) _
    exact ih (bound_nonneg lo hi.le hl R) rest next
      (fun j hj => hb j (List.mem_cons_of_mem _ hj)) (supported_cut supp _ _) low

variable {t q α : ℝ} {E : Finset (I × I)}
theorem physical_chain (eig : PositivePair t q E α v)
    (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (D : ℕ) (hd : ∀ i, degree E i ≤ D)
    (R : ℕ) (l : List I) (all : ∀ i, i∈l) (nodup : l.Nodup)
    (hl : 0≤L) :
    chainBound R (delta (q^(D+2))) L l.length ≤ test R l (T t q E) (L/α) := by
  let c := q^(D+2)
  let M := (L/α) • T t q E
  have actualStable (i : I) := actual t q ht lt hq hc E i (hd i)
  have st : ∀ i ∈ l, Stable M (changeAt i) c := fun i _ =>
    (actualStable i).scale (div_nonneg hl eig.root.le)
  have hev : T t q E *ᵥ v = α • v := funext eig.eigen
  have hb : ∀ i ∈ l, ∀ x, v x ≤ c*v (changeAt i x) := fun i _ =>
    (actualStable i).eigen (fun j => (eig.positive j).le) eig.root hev
  have supp : Supported M (fun _ => true) := by
    intro i j e
    contradiction
  have big : Minor M (fun _ => true) v L := by
    intro i _
    dsimp [M]
    rw [vector_scale eig,div_mul_cancel₀ _ eig.root.ne']
  have b := minor_chain R hl l nodup st hb supp (fun i => (eig.positive i).le)
    big plus (retained l)
  rw [scalar_read _ _ _ all v] at b
  exact le_of_mul_le_mul_right b (eig.positive plus)

#print axioms visit_bound
#print axioms cut_bound
#print axioms chain_constant
#print axioms minor_chain
#print axioms physical_chain
end Fold150Return

