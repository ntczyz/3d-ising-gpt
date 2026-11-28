import RodTransfer131

namespace RodBranch131
open PowerSeries RodTransfer131
noncomputable section
abbrev S := PowerSeries ℝ
def a : S := 1+X^4
def b : S := X^4-X^6
def ratio (n : ℕ) : S := q (n+1)*(q n)⁻¹

theorem q_unit (n : ℕ) : constantCoeff ℝ (q n)=1 :=
  Linked131.Qunit _ _ (fun s _ => CubicSupport131.ground s)

theorem inv_unit {x : S} (h : constantCoeff ℝ x=1) : x⁻¹*x=1 :=
  PowerSeries.inv_mul_cancel _ (by rw [h]; norm_num)

theorem cancel {x y z : S} (h : x*z=y*z) (hu : constantCoeff ℝ z=1) : x=y := by
  have eqn := congrArg (fun t : S => t*z⁻¹) h
  simpa only [mul_assoc,show z*z⁻¹=1 from (mul_comm _ _).trans (inv_unit hu),mul_one] using eqn

theorem ratio_mul (n : ℕ) : ratio n*q n=q (n+1) := by
  rw [ratio,mul_assoc,inv_unit (q_unit n),mul_one]
theorem ratio_unit (n : ℕ) : constantCoeff ℝ (ratio n)=1 := by
  have h := congrArg (constantCoeff ℝ) (ratio_mul n)
  simpa only [map_mul,q_unit,mul_one] using h

def cas (n : ℕ) := q (n+2)*q n-q (n+1)^2
theorem cas_step (n : ℕ) : cas (n+1)=b*cas n := by
  change q (n+1+2)*q (n+1)-q (n+2)^2=b*(q (n+2)*q n-q (n+1)^2)
  rw [recurrence (n+1)]
  change (a*q (n+2)-b*q (n+1))*q (n+1)-q (n+2)^2=_
  have h : q (n+2)=a*q (n+1)-b*q n := recurrence n
  linear_combination -q (n+2)*h
theorem cassini (n : ℕ) : cas n=X^(4*n+10)*(1-X^2)^(n+1) := by
  induction n with
  | zero =>
    unfold cas
    rw [recurrence 0,initial.1,initial.2]
    ring
  | succ n ih =>
    rw [cas_step,ih,b,show 4*(n+1)+10=(4*n+10)+4 by omega,pow_add,pow_succ (1-X^2) (n+1)]
    ring

theorem increment (n : ℕ) : (X:S)^(4*n+10) ∣ ratio (n+1)-ratio n := by
  have clear : (ratio (n+1)-ratio n)*(q (n+1)*q n)=cas n := by
    rw [sub_mul]
    calc
      _ = (ratio (n+1)*q (n+1))*q n-(ratio n*q n)*q (n+1) := by ring
      _ = _ := by rw [ratio_mul,ratio_mul]; unfold cas; ring
  refine ⟨(1-X^2)^(n+1)*(q (n+1)*q n)⁻¹,?_⟩
  apply cancel (z:=q (n+1)*q n) _ (by rw [map_mul,q_unit,q_unit,one_mul])
  have inv := inv_unit (x:=q (n+1)*q n) (by rw [map_mul,q_unit,q_unit,one_mul])
  rw [clear,cassini,mul_assoc _ _ (q (n+1)*q n),mul_assoc _ _ (q (n+1)*q n),inv,mul_one]

theorem stable (n m k : ℕ) (hn : n≤m) (hk : k<4*n+10) :
    coeff ℝ k (ratio m)=coeff ℝ k (ratio n) := by
  induction m,hn using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have v := X_pow_dvd_iff.mp (increment m) k (by omega)
    rw [map_sub,sub_eq_zero] at v
    exact v.trans ih

def root : S := PowerSeries.mk (fun k => coeff ℝ k (ratio k))
theorem agrees (n k : ℕ) (hk : k<4*n+10) : coeff ℝ k root=coeff ℝ k (ratio n) := by
  rw [root,coeff_mk]
  exact (stable k (k+n) k (by omega) (by omega)).symm.trans (stable n (k+n) k (by omega) hk)
theorem remainder (n d : ℕ) (h : d≤4*n+10) : (X:S)^d ∣ root-ratio n := by
  apply X_pow_dvd_iff.mpr
  intro k hk
  rw [map_sub,agrees n k (by omega),sub_self]
theorem value_zero : constantCoeff ℝ root=1 := by
  rw [←coeff_zero_eq_constantCoeff_apply,agrees 0 0 (by decide),coeff_zero_eq_constantCoeff_apply,ratio_unit]

theorem ratio_rec (n : ℕ) : ratio (n+1)*ratio n-a*ratio n+b=0 := by
  apply cancel (z:=q n) _ (q_unit n)
  rw [add_mul,sub_mul,mul_assoc,mul_assoc,ratio_mul,ratio_mul,zero_mul]
  change (q (n+2)-a*q (n+1))+b*q n=0
  rw [recurrence n]
  unfold a b
  ring

theorem quadratic : root^2-a*root+b=0 := by
  ext k
  have h1 := remainder (k+1) (k+1) (by omega)
  have h2 := remainder k (k+1) (by omega)
  have sub := dvd_add (dvd_mul_of_dvd_left h1 root) (dvd_mul_of_dvd_right h2 (ratio (k+1)-a))
  have idn : root^2-a*root+b =
      (root-ratio (k+1))*root+(ratio (k+1)-a)*(root-ratio k) := by
    linear_combination ratio_rec k
  rw [←idn] at sub
  have vanish := X_pow_dvd_iff.mp sub k (by omega)
  simpa only [map_zero] using vanish

theorem unique (v : S) (v0 : constantCoeff ℝ v=1) (hv : v^2-a*v+b=0) : v=root := by
  have prod : (v-root)*(v+root-a)=0 := by linear_combination hv-quadratic
  apply sub_eq_zero.mp
  apply cancel (z:=v+root-a)
  · simpa only [zero_mul] using prod
  · simp [a,v0,value_zero]

def gain (v : S) := 2*Pressure131.E v*v⁻¹
theorem gain_times {v : S} (h : constantCoeff ℝ v=1) : gain v*v=2*Pressure131.E v := by
  rw [gain,mul_assoc,inv_unit h,mul_one]
theorem gain_mul {u v : S} (hu : constantCoeff ℝ u=1) (hv : constantCoeff ℝ v=1) :
    gain (u*v)=gain u+gain v := by
  have hp : constantCoeff ℝ (u*v)=1 := by rw [map_mul,hu,hv,mul_one]
  apply cancel (z:=u*v) _ hp
  calc
    _ = 2*(Pressure131.E u*v+u*Pressure131.E v) := by rw [gain_times hp,Pressure131.E_mul]
    _ = gain u*u*v+gain v*v*u := by rw [gain_times hu,gain_times hv]; ring
    _ = _ := by ring

theorem physical_gain (n : ℕ) :
    Linked131.F CubicSupport131.per (rod (n+1))-Linked131.F CubicSupport131.per (rod n)=gain (ratio n) := by
  rw [rod_energy,rod_energy]
  change gain (q (n+1))-gain (q n)=_
  rw [←ratio_mul n,gain_mul (ratio_unit n) (q_unit n),add_sub_cancel_right]

theorem gain_congr {u v : S} (hu : constantCoeff ℝ u=1) (hv : constantCoeff ℝ v=1)
    (d : ℕ) (h : (X:S)^d∣u-v) : (X:S)^d∣gain u-gain v := by
  have eh : (X:S)^d∣Pressure131.E u-Pressure131.E v := by
    apply X_pow_dvd_iff.mpr
    intro k hk
    have base := X_pow_dvd_iff.mp h k hk
    rw [map_sub,sub_eq_zero] at base
    rw [map_sub]
    change JetDisk130.c (Pressure131.E u) k-JetDisk130.c (Pressure131.E v) k=0
    simp only [Pressure131.coeff_E]
    change k*coeff ℝ k u-k*coeff ℝ k v=0
    rw [base,sub_self]
  have clear : (gain u-gain v)*(u*v)=
      (Pressure131.E u-Pressure131.E v)*(2*v)-(u-v)*(2*Pressure131.E v) := by
    calc
      _ = gain u*u*v-gain v*v*u := by ring
      _ = _ := by rw [gain_times hu,gain_times hv]; ring
  have div := dvd_sub (dvd_mul_of_dvd_left eh (2*v)) (dvd_mul_of_dvd_left h (2*Pressure131.E v))
  rw [←clear] at div
  have more := dvd_mul_of_dvd_left div (u*v)⁻¹
  have uv : constantCoeff ℝ (u*v)=1 := by rw [map_mul,hu,hv,mul_one]
  rwa [mul_assoc,show (u*v)*(u*v)⁻¹=1 from (mul_comm _ _).trans (inv_unit uv),mul_one] at more

theorem physical_coeff (n k : ℕ) (hk : k<4*n+10) :
    coeff ℝ k (Linked131.F CubicSupport131.per (rod (n+1))-Linked131.F CubicSupport131.per (rod n))=
      coeff ℝ k (gain root) := by
  rw [physical_gain]
  have h := X_pow_dvd_iff.mp (gain_congr value_zero (ratio_unit n) (4*n+10) (remainder n _ le_rfl)) k hk
  rw [map_sub,sub_eq_zero] at h
  exact h.symm

def discr : S := 2*root-a
theorem square_root : discr^2=(1-X^4)^2+4*X^6 := by
  have h := quadratic
  unfold discr a b at *
  linear_combination 4*h

theorem additive_E (u v : S) : Pressure131.E (u+v)=Pressure131.E u+Pressure131.E v := by
  simp [Pressure131.E,mul_add]

/-- Elimination of the remaining derivative in the resummed axial contribution. -/
theorem algebraic_gain :
    (root*discr)*gain root=8*X^4*root-8*X^4+12*X^6 := by
  have da : Pressure131.E a=4*X^4 := by
    rw [a,additive_E,Pressure131.E_one,zero_add,Pressure131.E_pow]
    norm_num
  have db : Pressure131.E b=4*X^4-6*X^6 := by
    rw [b,Pressure131.E_sub,Pressure131.E_pow,Pressure131.E_pow]
    norm_num
  have h := congrArg Pressure131.E quadratic
  rw [additive_E,Pressure131.E_sub,pow_two,Pressure131.E_mul,Pressure131.E_mul,da,db] at h
  have ez : Pressure131.E (0:S)=0 := by simp [Pressure131.E]
  rw [ez] at h
  calc
    _ = discr*(gain root*root) := by ring
    _ = _ := by rw [gain_times value_zero]; unfold discr; linear_combination 2*h

theorem gain_denominator_unit : constantCoeff ℝ (root*discr)=1 := by
  norm_num [discr,value_zero,a]

def delta : S := (1-X^4)^2+4*X^6
def equation (g : S) :=
  (X^2-1)*delta*g^2-4*(3*X^2-2)*delta*g+16*X^6*(2*X^4+9*X^2-6)

/-- A scalar equation for the summed axial energy, with both the transfer
eigenvalue and its derivative eliminated. -/
theorem gain_equation : equation (gain root)=0 := by
  let g := gain root
  let u := a*g-8*X^4
  let v := 2*b*g-8*X^4+12*X^6
  have elim : u*root=v := by
    dsimp only [u,v,g]
    have h := algebraic_gain
    unfold discr at h
    linear_combination h-2*(gain root)*quadratic
  have res : v^2-a*v*u+b*u^2=0 := by
    rw [←elim]
    linear_combination u^2*quadratic
  have cleared : (X:S)^4*equation g=0 := by
    rw [←res]
    dsimp only [u,v,equation,delta,a,b]
    ring
  exact (mul_eq_zero.mp cleared).resolve_left (pow_ne_zero _ PowerSeries.X_ne_zero)

theorem gain_zero : constantCoeff ℝ (gain root)=0 := by simp [gain,Pressure131.E]
theorem gain_unique (v : S) (vz : constantCoeff ℝ v=0) (hv : equation v=0) : v=gain root := by
  have nonzero : (X^2-1)*delta*(v+gain root)-4*(3*X^2-2)*delta≠0 := by
    intro zero
    have ev := congrArg (constantCoeff ℝ) zero
    norm_num [delta,vz,gain_zero] at ev
  have prod : (v-gain root)*((X^2-1)*delta*(v+gain root)-4*(3*X^2-2)*delta)=0 := by
    have hg := gain_equation
    unfold equation at hv hg
    linear_combination hv-hg
  exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right nonzero)

end
end RodBranch131
