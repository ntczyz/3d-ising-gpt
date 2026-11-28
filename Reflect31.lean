import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.LinearAlgebra.Matrix.ToLin
namespace Reflect31
open scoped BigOperators
variable {ι : Type*} [Fintype ι]
def energy (A : ι → ι → ℝ) (v : ι → ℝ) :=
  ∑ i, ∑ j, v i*A i j*v j
def PSD (A : ι → ι → ℝ) := ∀ v, 0 ≤ energy A v
def cut (s : ι → Bool) (A : ι → ι → ℝ) (i j : ι) := if s i=s j then A i j else 0
def part (s : ι → Bool) (b : Bool) (v : ι → ℝ) (i : ι) := if s i=b then v i else 0
theorem cut_energy (s : ι → Bool) (A : ι → ι → ℝ) (v : ι → ℝ) :
    energy (cut s A) v = energy A (part s true v) + energy A (part s false v) := by
  unfold energy
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases hi : s i <;> cases hj : s j <;> simp [cut,part,hi,hj]
def mix (q : ℝ) (s : ι → Bool) (A : ι → ι → ℝ) (i j : ι) :=
  q*A i j+(1-q)*cut s A i j
theorem mix_energy (s : ι → Bool) (A : ι → ι → ℝ) (v : ι → ℝ) (q : ℝ) :
    energy (mix q s A) v=q*energy A v+(1-q)*energy (cut s A) v := by
  unfold energy
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold mix
  ring
theorem cut_psd (s : ι → Bool) {A : ι → ι → ℝ} (h : PSD A) : PSD (cut s A) := by
  intro v
  rw [cut_energy]
  exact add_nonneg (h _) (h _)
def sweep (q : ℝ) (A : ι → ι → ℝ) : List (ι → Bool) → ι → ι → ℝ
  | [] => A
  | s::ss => mix q s (sweep q A ss)
def only (A : ι → ι → ℝ) : List (ι → Bool) → ι → ι → ℝ
  | [] => A
  | s::ss => cut s (only A ss)
theorem sweep_lower (q : ℝ) (hq : 0≤q) (hq' : q≤1) (A : ι → ι → ℝ)
    (h : PSD A) (ss : List (ι → Bool)) (v : ι → ℝ) :
    (1-q)^ss.length*energy (only A ss) v ≤ energy (sweep q A ss) v := by
  have both : ∀ (l : List (ι → Bool)), PSD (sweep q A l) ∧
      ∀ z, (1-q)^l.length*energy (only A l) z ≤ energy (sweep q A l) z := by
    intro l
    induction l with
    | nil => exact ⟨h,fun _ => by simp [only,sweep]⟩
    | cons s l ih =>
      obtain ⟨ihp,ihb⟩ := ih
      have hpos : 0≤1-q := sub_nonneg.mpr hq'
      constructor
      · intro z
        rw [sweep,mix_energy]
        exact add_nonneg (mul_nonneg hq (ihp _)) (mul_nonneg hpos (cut_psd s ihp _))
      · intro z
        rw [sweep,mix_energy,only,cut_energy,cut_energy,List.length_cons,pow_succ]
        have e := add_le_add (ihb (part s true z)) (ihb (part s false z))
        have e' := mul_le_mul_of_nonneg_left e hpos
        have non := mul_nonneg hq (ihp z)
        linarith only [e',non]
  exact (both ss).2 v
theorem sweep_entry (q : ℝ) (A : ι → ι → ℝ) (ss : List (ι → Bool)) (i j : ι) :
    sweep q A ss i j = q^(ss.filter (fun s => s i != s j)).length * A i j := by
  induction ss with
  | nil => simp [sweep]
  | cons s ss ih =>
    cases hi : s i <;> cases hj : s j <;>
      simp [sweep,mix,cut,hi,hj,ih,pow_succ] <;> ring
theorem only_entry (A : ι → ι → ℝ) (ss : List (ι → Bool)) (i j : ι) :
    only A ss i j = if ∀ s ∈ ss, s i=s j then A i j else 0 := by
  induction ss with
  | nil => simp [only]
  | cons s ss ih =>
    by_cases h : s i=s j <;> simp [only,cut,ih,h]
def PD (A : ι → ι → ℝ) := ∀ v, (∃ i, v i ≠ 0) → 0<energy A v
theorem strict_sweep (q : ℝ) (hq : 0≤q) (hq' : q<1) (A : ι → ι → ℝ)
    (h : PSD A) (hd : ∀ i, 0<A i i) (ss : List (ι → Bool))
    (sep : ∀ i j, (∀ s ∈ ss, s i=s j) → i=j) : PD (sweep q A ss) := by
  classical
  intro v hv
  have diag : ∀ i j, only A ss i j = if i=j then A i i else 0 := by
    intro i j
    rw [only_entry]
    by_cases hi : i=j
    · subst j; simp
    · have hn : ¬ (∀ s ∈ ss, s i=s j) := fun hh => hi (sep i j hh)
      simp [hi,hn]
  have en : energy (only A ss) v = ∑ i, (v i)^2 * A i i := by
    unfold energy
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · rw [diag]; simp; ring
    · intro j _ hj; rw [diag]; simp [Ne.symm hj]
    · simp
  obtain ⟨i,hi⟩ := hv
  have z := Finset.sum_pos' (s:=Finset.univ) (f:=fun j => (v j)^2*A j j)
    (fun j _ => mul_nonneg (sq_nonneg _) (hd j).le)
    ⟨i,Finset.mem_univ _,mul_pos (sq_pos_of_ne_zero hi) (hd i)⟩
  apply lt_of_lt_of_le _ (sweep_lower q hq hq'.le A h ss v)
  rw [en]
  exact mul_pos (pow_pos (sub_pos.mpr hq') _) z
def act (U : ι → ι → ℝ) (v : ι → ℝ) i := ∑ j, U i j*v j
theorem energy_act (A : ι → ι → ℝ) (v : ι → ℝ) :
    energy A v = ∑ i, v i*act A v i := by
  simp [energy,act,Finset.mul_sum,mul_assoc]
theorem kernel_injective {U : ι → ι → ℝ} (h : PD U) (v : ι → ℝ)
    (hv : ∃ i, v i≠0) : ∃ i, act U v i≠0 := by
  by_contra! hn
  have z := h v hv
  rw [energy_act] at z
  simp [hn] at z
theorem ones_psd : PSD (fun _ _ : ι => (1:ℝ)) := by
  intro v
  have eq : energy (fun _ _ : ι => (1:ℝ)) v = (∑ i, v i)^2 := by
    simp [energy,pow_two,Finset.sum_mul,Finset.mul_sum,mul_comm]
  rw [eq]
  exact sq_nonneg _
def contract (U A : ι → ι → ℝ) (x y : ι) := ∑ i, ∑ j, U i x*A i j*U j y
theorem contract_energy (U A : ι → ι → ℝ) (v : ι → ℝ) :
    energy (contract U A) v = energy A (act U v) := by
  unfold energy contract act
  simp only [Finset.mul_sum,Finset.sum_mul]
  conv_lhs =>
    arg 2; ext x
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs =>
    arg 2; ext x
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring
def coords (W : ℕ) := List.ofFn (fun i : Fin W => fun x : Fin W → Bool => x i)
theorem coordinates_separate (W : ℕ) (x y : Fin W → Bool)
    (h : ∀ s ∈ coords W, s x=s y) : x=y := by
  funext i
  exact h _ ((List.mem_ofFn _ _).mpr ⟨i,rfl⟩)
abbrev Row (W : ℕ) := Fin W → Bool
def longitudinal (W : ℕ) (q : ℝ) := sweep q (fun _ _ : Row W => (1:ℝ)) (coords W)
def physical (W : ℕ) (q : ℝ) (C : Row W → ℝ) (A : Row W → Row W → ℝ) :=
  contract (fun i x => C i*longitudinal W q i x) (sweep q A (coords W))
theorem step_PD (W : ℕ) (q : ℝ) (hq : 0≤q) (hq' : q<1) (C : Row W → ℝ)
    (hc : ∀ x, 0<C x) (A : Row W → Row W → ℝ) (h : PSD A) (hd : ∀ i, 0<A i i) :
    PD (physical W q C A) := by
  have k := strict_sweep q hq hq' _ ones_psd (fun _ => zero_lt_one) (coords W)
    (coordinates_separate W)
  have a := strict_sweep q hq hq' A h hd (coords W) (coordinates_separate W)
  intro v hv
  rw [physical,contract_energy]
  apply a
  obtain ⟨i,hi⟩ := kernel_injective k v hv
  refine ⟨i,?_⟩
  have he : act (fun i x => C i*longitudinal W q i x) v i =
      C i * act (longitudinal W q) v i := by simp [act, Finset.mul_sum,mul_assoc]
  rw [he]
  exact mul_ne_zero (hc i).ne' hi
theorem pd_psd {A : ι → ι → ℝ} (h : PD A) : PSD A := by
  intro v
  by_cases hv : ∃ i, v i≠0
  · exact (h v hv).le
  · push_neg at hv
    simp [energy,hv]
theorem pd_diag {A : ι → ι → ℝ} (h : PD A) (i : ι) : 0<A i i := by
  classical
  let v : ι → ℝ := fun j => if j=i then 1 else 0
  have hh := h v ⟨i,by simp [v]⟩
  simpa [v,energy,ite_mul,mul_ite] using hh
theorem finite_layers (W n : ℕ) (q : ℝ) (hq : 0≤q) (hq' : q<1) (C : Row W → ℝ)
    (hc : ∀ x, 0<C x) : PD ((physical W q C)^[n+1] (fun _ _ => 1)) := by
  induction n with
  | zero => exact step_PD W q hq hq' C hc _ ones_psd (fun _ => zero_lt_one)
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact step_PD _ _ hq hq' _ hc _ (pd_psd ih) (pd_diag ih)
theorem perron_strict (W : ℕ) (q : ℝ) (hq : 0≤q) (hq' : q<1) (C : Row W → ℝ)
    (hc : ∀ x, 0<C x) (A : Row W → Row W → ℝ) (h : PSD A) (hd : ∀ i, 0<A i i)
    (l : ℝ) (hl : 0<l) (eig : ∀ i j, physical W q C A i j = l*A i j) : PD A := by
  intro v hv
  have he := step_PD W q hq hq' C hc A h hd v hv
  have identity : energy (physical W q C A) v = l*energy A v := by
    unfold energy
    simp only [eig,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [identity] at he
  exact pos_of_mul_pos_right he hl.le
theorem factor_size (W : ℕ) {κ : Type*} [Fintype κ]
    (A : Matrix (Row W) (Row W) ℝ) (h : PD A)
    (L : Matrix (Row W) κ ℝ) (B : Matrix κ (Row W) ℝ) (eq : L*B=A) :
    2^W ≤ Fintype.card κ := by
  have inj : Function.Injective B.mulVecLin := by
    apply (LinearMap.ker_eq_bot).mp
    rw [LinearMap.ker_eq_bot']
    intro v hv
    by_contra hn
    have hx : ∃ i, v i≠0 := by
      by_contra! hz
      exact hn (funext hz)
    obtain ⟨i,hi⟩ := kernel_injective h v hx
    have bz : B.mulVec v = 0 := hv
    have az : A.mulVec v = 0 := by rw [←eq,←Matrix.mulVec_mulVec,bz,Matrix.mulVec_zero]
    exact hi (congrFun az i)
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  simpa [FiniteDimensional.finrank_fintype_fun_eq_card,Row,Fintype.card_fun] using dim
end Reflect31




