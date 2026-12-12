import Words155Invariant
import Rayleigh150
open Finset Mirror150
open scoped Matrix BigOperators
noncomputable section
namespace Words155
variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {H : Sq X} {v : X → ℝ}

def congrue (B H : Sq X) : Sq X := B * H * Bᵀ

theorem form_eq (H : Sq X) (v : X → ℝ) : form H v =
    Perron150.quad (fun i j => H i j) v := by
  simp only [Perron150.quad,Perron150.bil,form,Matrix.mulVec,Matrix.dotProduct,
    mul_sum,mul_assoc]

theorem form_null [DecidableEq X] (p : PSD H) (e : form H v=0) : H *ᵥ v=0 := by
  have hs : ∀ i j,H i j = H j i := fun i j => congrArg (fun M : Sq X => M j i) p.1
  rw [form_eq] at e
  funext i
  have b : Perron150.bil (fun i j => H i j) (Perron150.point i) v =
      (H *ᵥ v) i := by
    simp [Perron150.bil,Perron150.point,Matrix.mulVec,Matrix.dotProduct,ite_mul]
  rw [Pi.zero_apply,←b]
  apply Perron150.no_linear _ (Perron150.quad (fun i j => H i j) (Perron150.point i))
  intro t
  have h := p.2 (fun j => v j + (-t)*Perron150.point i j)
  rw [form_eq,Perron150.perturb hs,e] at h
  linarith only [h]

theorem form_back (B H : Sq X) (v : X → ℝ) :
    form (congrue B H) v = form H (back B v) := by
  rw [form,form,congrue,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec]
  let z := H *ᵥ (Bᵀ *ᵥ v)
  change (∑ i, v i * (B *ᵥ z) i) = ∑ i, (back B v) i * z i
  simp only [back_apply,Matrix.mulVec,Matrix.dotProduct,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))

theorem form_sum (F : Y → Sq X) (v : X → ℝ) :
    form (∑ y,F y) v = ∑ y,form (F y) v := by
  simp only [form,Matrix.mulVec,Matrix.dotProduct,Matrix.sum_apply,sum_mul,mul_sum]
  rw [sum_comm (s:=(univ : Finset Y))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

theorem form_scale (a : ℝ) (H : Sq X) (v : X → ℝ) :
    form (a • H) v = a * form H v := by
  simp only [form,Matrix.mulVec,Matrix.dotProduct,Matrix.smul_apply,smul_eq_mul,
    mul_sum,mul_assoc,mul_left_comm _ a]

theorem PSD.congr (p : PSD H) (B : Sq X) : PSD (congrue B H) := by
  constructor
  · rw [congrue,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_mul,p.1,
      mul_assoc]
  · intro v
    rw [form_back]
    exact p.2 _

theorem PSD.sum (F : Y → Sq X) (p : ∀ y,PSD (F y)) :
    PSD (∑ y,F y) := by
  constructor
  · rw [Matrix.transpose_sum]
    exact sum_congr rfl (fun y _ => (p y).1)
  · intro v
    rw [form_sum]
    exact sum_nonneg (fun y _ => (p y).2 _)

theorem PSD.scale (p : PSD H) {a : ℝ} (hn : 0≤a) : PSD (a • H) := by
  constructor
  · rw [Matrix.transpose_smul,p.1]
  · intro v
    rw [form_scale]
    exact mul_nonneg hn (p.2 _)

theorem PSD.strict [DecidableEq X] (p : PSD H) (e : ∀ v,H *ᵥ v=0 → v=0) : SPD H := by
  refine ⟨p.1,fun v h => (p.2 _).lt_of_ne ?_⟩
  intro w
  exact h (e _ (form_null p w.symm))

def nullSpace (H : Sq X) : Submodule ℝ (X → ℝ) := LinearMap.ker (back Hᵀ)

theorem null_iff : v∈nullSpace H ↔ H *ᵥ v=0 := by
  change Hᵀᵀ *ᵥ v=0 ↔ _
  rw [Matrix.transpose_transpose]

theorem form_iff [DecidableEq X] (p : PSD H) : v∈nullSpace H ↔ form H v=0 := by
  rw [null_iff]
  exact ⟨fun e => by simp [form,e],form_null p⟩

theorem positive_avoids (p : ∀ i j,0<H i j) : Avoids (nullSpace H) := by
  intro v e n
  rw [null_iff] at e
  by_contra nz
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  have hp : 0<(H *ᵥ v) i := sum_pos' (fun j _ => mul_nonneg (p i j).le (n j))
    ⟨i,mem_univ _,mul_pos (p _ _) ((n i).lt_of_ne (Ne.symm hi))⟩
  rw [e,Pi.zero_apply] at hp
  exact hp.false

theorem sum_null [DecidableEq X] {F : Y → Sq X} {c : Y → ℝ}
    {B : Y → Sq X} (p : ∀ y, PSD (F y)) (w : ∀ y,0<c y)
    (e : form (∑ y,c y • congrue (B y) (F y)) v=0) (i : Y) :
    back (B i) v ∈ nullSpace (F i) := by
  simp only [form_sum,form_scale,form_back] at e
  rw [form_iff (p i)]
  have k := sum_eq_zero_iff_of_nonneg (s:=univ) (fun y _ =>
    mul_nonneg (w y).le ((p y).2 (back (B y) v)))
  exact (mul_eq_zero.mp (k.mp e i (mem_univ _))).resolve_left (w i).ne'

#print axioms form_null
#print axioms form_back
#print axioms PSD.congr
#print axioms PSD.strict
#print axioms positive_avoids
#print axioms sum_null
end Words155

