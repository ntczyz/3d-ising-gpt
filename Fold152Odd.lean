import Fold152Support
open Finset
open scoped BigOperators
noncomputable section
namespace Fold152
variable {I E : Type*} [DecidableEq I] [Fintype I]
local notation "S" => Finset I

structure Good (W : S → ℝ) extends Factor W : Prop where
  lattice : Lattice W
  ratio : Monotone (fun x => W xᶜ / W x)

theorem spin_compl (i : I) (x : S) : spin i xᶜ= - spin i x := by
  by_cases e : i∈x <;> simp [spin,e]

theorem spin_antitone (i : I) : Antitone (spin i) := by
  intro x y h
  by_cases e : i∈x
  · simp [spin,e,h e]
  by_cases d : i∈y <;> simp [spin,e,d]

theorem Good.single {J : ℝ} (p : 0≤J) (i : I) : Good (bond J (spin i)) := by
  refine ⟨bond_factor p (spin_char i),?_,?_⟩
  · intro x y
    simp only [bond,←Real.exp_add]
    by_cases e : i∈x <;> by_cases d : i∈y <;> simp [spin,e,d]
  intro x y h
  simp only [bond,spin_compl,←Real.exp_sub,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (spin_antitone i h) p]

theorem Good.pair {J : ℝ} (p : 0≤J) (i j : I) :
    Good (bond J (fun x => spin i x * spin j x)) := by
  refine ⟨bond_factor p ((spin_char i).mul (spin_char j)),?_,?_⟩
  · intro x y
    simp only [bond,←Real.exp_add,Real.exp_le_exp]
    by_cases e : i∈x <;> by_cases d : i∈y <;> by_cases a : j∈x <;> by_cases b : j∈y <;>
      simp [spin,e,d,a,b] <;> linarith
  intro x y _
  simp only [bond,spin_compl,neg_mul_neg,←Real.exp_sub,sub_self,le_refl]

theorem Good.mul {f g : S → ℝ} (hf : Good f) (hg : Good g) : Good (fun x => f x*g x) := by
  refine ⟨hf.toFactor.mul hg.toFactor,?_,?_⟩
  · intro x y
    have h := mul_le_mul (hf.lattice x y) (hg.lattice x y) (mul_pos (hg.pos _) (hg.pos _)).le
      (mul_pos (hf.pos _) (hf.pos _)).le
    dsimp only
    linarith only [h]
  intro x y h
  have p := mul_le_mul (hf.ratio h) (hg.ratio h) (div_pos (hg.pos _) (hg.pos _)).le
    (div_pos (hf.pos _) (hf.pos _)).le
  simpa only [←mul_div_mul_comm] using p

theorem Good.block {w : E → S → ℝ} (hw : ∀ e, Good (w e)) (A : Finset E) :
    Good (Fold152.block w A) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    have u : Good (fun _ : S => (1:ℝ)) := by
      refine ⟨Factor.unit,fun _ _ => le_rfl,fun _ _ _ => le_rfl⟩
    simpa [Fold152.block] using u
  | @insert e A he ih =>
    rw [show Fold152.block w (insert e A) = (fun x => w e x*Fold152.block w A x) by
      funext x; simp [Fold152.block,he]]
    exact (hw e).mul ih

def mag (A x : S) := ∑ i∈A, spin i x
def offset (A x : S) := ((A.card:ℝ)+1)+(mag A x - chi A x)

theorem offset_pos (A x : S) : 0≤offset A x := by
  have c : chi A x ≤ 1 := by rcases (chi_char A).sign x with h|h <;> linarith
  have h : (∑ _i∈A,(-1 : ℝ)) ≤ mag A x := sum_le_sum (fun i _ => by
    rcases (spin_char i).sign x with e|e <;> linarith)
  simp only [sum_const,nsmul_eq_mul] at h
  unfold offset
  linarith

theorem offset_dec (A : S) : Antitone (offset A) := by
  intro x y h
  have v (i : I) : 0 ≤ spin i x - spin i y := sub_nonneg.mpr (spin_antitone i h)
  by_cases e : ∀ i∈A,spin i x=spin i y
  · have a : mag A x=mag A y := sum_congr rfl e
    have b : chi A x=chi A y := prod_congr rfl e
    simp [offset,a,b]
  push_neg at e
  obtain ⟨i,hi,ne⟩ := e
  have d : spin i x-spin i y=2 := by
    rcases (spin_char i).sign x with a|a <;> rcases (spin_char i).sign y with b|b <;>
      first | exact (ne (a.trans b.symm)).elim | linarith [v i]
  have s := single_le_sum (f:=fun j => spin j x-spin j y) (fun j _ => v j) hi
  simp only [d,sum_sub_distrib] at s
  unfold offset mag
  rcases (chi_char A).sign x with a|a <;> rcases (chi_char A).sign y with b|b <;> linarith

theorem sum_compl (f : S → ℝ) : (∑ x, f xᶜ)=∑ x,f x :=
  Equiv.sum_comp (Equiv.ofBijective _ (show Function.Involutive (fun x : S => xᶜ) from
    fun _ => compl_compl _).bijective) _

theorem Good.odd {W : S → ℝ} (hw : Good W) (A : S) (ha : chi A univ = -1) :
    mean W (chi A) ≤ mean W (mag A) := by
  let r := fun x => W xᶜ / W x
  have rpos (x) : 0≤r x := (div_pos (hw.pos _) (hw.pos _)).le
  have h := reverse_fkg hw.pos hw.lattice rpos (offset_pos A) hw.ratio (offset_dec A)
  have cancel (x) : W x*r x=W xᶜ := mul_div_cancel₀ _ (hw.pos _).ne'
  have norm : mean W r = 1 := by
    unfold mean moment
    simp only [cancel,sum_compl]
    exact div_self (Zpos hw.pos).ne'
  rw [norm,one_mul] at h
  have neg (x : S) : offset A xᶜ = ((A.card:ℝ)+1) - (mag A x - chi A x) := by
    have v : chi A xᶜ= -chi A x := by
      rw [show xᶜ = flip univ x by ext; simp [flip],(chi_char A).mult,ha,neg_one_mul]
    simp only [offset,mag,spin_compl,sum_neg_distrib,v]
    ring
  have z := Zpos hw.pos
  unfold mean at h ⊢
  rw [div_le_div_right z] at h ⊢
  unfold moment at h ⊢
  have a (x) : W x*(r x*offset A x)=W xᶜ*offset A x := by rw [←mul_assoc,cancel]
  simp only [a] at h
  have q := sum_compl (fun x => W xᶜ*offset A x)
  simp only [compl_compl,neg] at q
  rw [←q] at h
  simp only [offset,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib] at h
  linarith only [h]

#print axioms Good.single
#print axioms Good.pair
#print axioms Good.block
#print axioms Good.odd
end Fold152
