import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open Matrix
open scoped Matrix BigOperators
namespace Support126
variable {n ι : Type*} [Fintype n] [Fintype ι]

def Q (A : Matrix n n ℝ) (v : n → ℝ) := v ⬝ᵥ (A *ᵥ v)

theorem sym_bilin (A : Matrix n n ℝ) (sym : Aᵀ = A) (v w : n → ℝ) :
    v ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ (A *ᵥ v) := by
  rw [dotProduct_mulVec, ← sym,vecMul_transpose,sym,dotProduct_comm]

theorem null_of_Q_zero (A : Matrix n n ℝ) (sym : Aᵀ=A) (pos : ∀ v, 0 ≤ Q A v)
    (v : n → ℝ) (hz : Q A v=0) : A *ᵥ v = 0 := by
  classical
  have annih : ∀ w : n → ℝ, w ⬝ᵥ (A *ᵥ v) = 0 := by
    intro w
    by_contra neg
    let z := w ⬝ᵥ (A *ᵥ v)
    let a := -(Q A w+1)/(2*z)
    have hn := pos (w+a • v)
    change v ⬝ᵥ (A *ᵥ v) = 0 at hz
    simp only [Q,mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,
      dotProduct_smul,smul_dotProduct,smul_eq_mul,hz,mul_zero,add_zero] at hn
    rw [sym_bilin A sym v w] at hn
    change 0 ≤ (Q A w + a*z) + a*z at hn
    have ha : a*z = -(Q A w+1)/2 := by
      dsimp [a,z]
      field_simp
      ring
    rw [ha] at hn
    linarith
  funext i
  simpa using annih (Pi.single i 1)

theorem q_sandwich (A B : Matrix n n ℝ) (v : n → ℝ) :
    Q (B*A*Bᵀ) v = Q A (Bᵀ *ᵥ v) := by
  unfold Q
  simp only [← mulVec_mulVec]
  rw [dotProduct_mulVec v B, ← transpose_transpose B, vecMul_transpose, transpose_transpose]

theorem q_sum (F : ι → Matrix n n ℝ) (s : Finset ι) (v : n → ℝ) :
    Q (∑ i ∈ s, F i) v = ∑ i ∈ s, Q (F i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Q]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    simpa [Q,add_mulVec,dotProduct_add] using congrArg (Q (F i) v + ·) ih

theorem kernel_invariant (A : Matrix n n ℝ) (B : ι → Matrix n n ℝ) (w : ι → ℝ)
    (l : ℝ) (sym : Aᵀ=A) (pos : ∀ v, 0 ≤ Q A v) (hw : ∀ i, 0<w i)
    (fixed : l • A = ∑ i, w i • (B i * A * (B i)ᵀ))
    (v : n → ℝ) (hv : A *ᵥ v = 0) (i : ι) :
    A *ᵥ ((B i)ᵀ *ᵥ v) = 0 := by
  have eqn := congrArg (fun H => Q H v) fixed
  change Q (l • A) v = Q (∑ j, w j • (B j * A * (B j)ᵀ)) v at eqn
  rw [q_sum (fun j => w j • (B j * A * (B j)ᵀ)) Finset.univ] at eqn
  have scalar : ∀ (c : ℝ) (H : Matrix n n ℝ), Q (c • H) v = c * Q H v := by
    intro c H
    simp [Q,smul_mulVec_assoc,dotProduct_smul]
  simp_rw [scalar,q_sandwich] at eqn
  have hq : Q A v = 0 := by simp [Q,hv]
  rw [hq,mul_zero] at eqn
  have hn : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ w j * Q A ((B j)ᵀ *ᵥ v) :=
    fun j _ => mul_nonneg (hw j).le (pos _)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hn).mp eqn.symm i (Finset.mem_univ i)
  exact null_of_Q_zero A sym pos _ ((mul_eq_zero.mp hz).resolve_left (hw i).ne')

def InSupport (A : Matrix n n ℝ) (x : n → ℝ) :=
  ∀ v : n → ℝ, A *ᵥ v = 0 → v ⬝ᵥ x = 0

theorem support_invariant (A : Matrix n n ℝ) (B : ι → Matrix n n ℝ) (w : ι → ℝ)
    (l : ℝ) (sym : Aᵀ=A) (pos : ∀ v, 0 ≤ Q A v) (hw : ∀ i, 0<w i)
    (fixed : l • A = ∑ i, w i • (B i * A * (B i)ᵀ))
    (x : n → ℝ) (hx : InSupport A x) (i : ι) :
    InSupport A (B i *ᵥ x) := by
  intro v hv
  rw [dotProduct_mulVec, ← transpose_transpose (B i),vecMul_transpose]
  exact hx _ (kernel_invariant A B w l sym pos hw fixed v hv i)

def kernelSpace (A : Matrix n n ℝ) : Submodule ℝ (n → ℝ) where
  carrier := {x | A *ᵥ x = 0}
  zero_mem' := mulVec_zero A
  add_mem' := by
    intro v t hv ht
    change A *ᵥ (v+t) = 0
    change A *ᵥ v = 0 at hv
    change A *ᵥ t = 0 at ht
    simp [mulVec_add,hv,ht]
  smul_mem' := by
    intro c v hv
    change A *ᵥ (c • v) = 0
    change A *ᵥ v = 0 at hv
    simp [mulVec_smul,hv]

theorem positive_of_irreducible (A : Matrix n n ℝ) (B : ι → Matrix n n ℝ)
    (w : ι → ℝ) (l : ℝ) (sym : Aᵀ=A) (pos : ∀ v, 0 ≤ Q A v)
    (hw : ∀ i, 0<w i) (fixed : l • A = ∑ i, w i • (B i * A * (B i)ᵀ))
    (nonzero : ∃ v, A *ᵥ v ≠ 0)
    (irred : ∀ S : Submodule ℝ (n → ℝ),
      (∀ v ∈ S, ∀ i, (B i)ᵀ *ᵥ v ∈ S) → S=⊥ ∨ S=⊤) :
    ∀ v : n → ℝ, v ≠ 0 → 0 < Q A v := by
  have dichotomy := irred (kernelSpace A)
    (fun v hv i => kernel_invariant A B w l sym pos hw fixed v hv i)
  obtain ⟨witness,hwit⟩ := nonzero
  rcases dichotomy with hb|ht
  · intro v hv
    apply lt_of_le_of_ne (pos v)
    intro eq
    have mem : v ∈ kernelSpace A := null_of_Q_zero A sym pos v eq.symm
    rw [hb] at mem
    exact hv ((Submodule.mem_bot ℝ).mp mem)
  · exfalso
    apply hwit
    change witness ∈ kernelSpace A
    rw [ht]
    exact Submodule.mem_top
end Support126
