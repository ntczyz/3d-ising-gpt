import Words153
open Mirror150 Finset
open scoped Matrix BigOperators
noncomputable section
namespace Words153
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {M H U : Sq I} {h : I → ℝ} {r u : ℝ}

def proj (h : I → ℝ) : Sq I := fun i j => h i*h j

theorem proj_norm (hn : ∑ i, h i*h i = 1) : Matrix.trace (proj h) = 1 := hn

theorem proj_left (he : H *ᵥ h = r • h) : H * proj h = r • proj h := by
  ext i j
  have e : ∑ k, H i k * h k = r * h i := congrFun he i
  simp only [Matrix.mul_apply,proj,Matrix.smul_apply,smul_eq_mul,←mul_assoc,←sum_mul,e]

theorem proj_pair (he : H *ᵥ h = r • h) (hn : ∑ i,h i*h i=1) :
    Matrix.trace (H * proj h) = r := by
  rw [proj_left he,Matrix.trace_smul,smul_eq_mul,proj_norm hn,mul_one]

theorem proj_square (hn : ∑ i,h i*h i=1) : proj h * proj h = proj h := by
  ext i j
  simp only [Matrix.mul_apply,proj]
  calc
    _ = (∑ k,h k*h k)*(h i*h j) := by
      rw [sum_mul]
      exact sum_congr rfl (fun k _ => by ring)
    _ = _ := by rw [hn,one_mul]

theorem residual (hs : Uᵀ=U) (hu : U *ᵥ h = u • h) (hn : ∑ i,h i*h i=1) :
    (U-u • proj h)ᵀ * (U-u • proj h) = U*U-u^2 • proj h := by
  have pt : (proj h)ᵀ=proj h := by ext i j; exact mul_comm _ _
  have q := proj_left hu
  have e := congrArg Matrix.transpose q
  rw [Matrix.transpose_mul,pt,hs,Matrix.transpose_smul,pt] at e
  rw [Matrix.transpose_sub,hs,Matrix.transpose_smul,pt,sub_mul,mul_sub,
    Matrix.mul_smul,q,mul_sub,Matrix.smul_mul,e,Matrix.smul_mul,
    Matrix.mul_smul,proj_square hn,sub_self,sub_zero,smul_smul,sq]

theorem symmetric_entry (hs : Hᵀ=H) (i j : I) : H j i = H i j :=
  congrArg (fun X : Sq I => X i j) hs

theorem cross {a b x y : ℝ} (ha : 0<a) (hb : 0<b) :
    2 * |x| * |y| ≤ (x^2/a)*b + (y^2/b)*a := by
  apply le_of_mul_le_mul_right _ (mul_pos ha hb)
  have p := sq_nonneg (|x| *b-|y| *a)
  rw [sub_sq,mul_pow,mul_pow, sq_abs,sq_abs] at p
  field_simp
  linarith only [p]

theorem schur (hs : Hᵀ=H) (he : H *ᵥ h=r • h) (hp : ∀ i, 0<h i)
    (hm : ∀ i j, |M i j|≤H i j) (x : I → ℝ) :
    |∑ i,∑ j,x j*M j i*x i| ≤ r * ∑ i,(x i)^2 := by
  let f (i j : I) := H i j * ((x i)^2 / h i * h j)
  have row (i : I) : ∑ j,f i j = r*(x i)^2 := by
    have e : ∑ j,H i j*h j = r*h i := congrFun he i
    have hi := hp i
    calc
      _ = (x i)^2 / h i * (∑ j,H i j*h j) := by
        rw [mul_sum]
        exact sum_congr rfl (fun j _ => by dsimp [f]; ring)
      _ = _ := by rw [e]; field_simp; ring
  have k (i j : I) : |x j * M j i * x i| ≤ (f i j+f j i)/2 := by
    rw [abs_mul,abs_mul]
    have hji := (abs_nonneg (M j i)).trans (hm j i)
    have a := mul_le_mul_of_nonneg_left (cross (x:=x i) (y:=x j) (hp i) (hp j)) hji
    have b := mul_le_mul_of_nonneg_right (hm j i)
      (mul_nonneg (abs_nonneg (x i)) (abs_nonneg (x j)))
    dsimp [f]
    rw [←symmetric_entry hs i j]
    linarith only [a,b]
  have z : (∑ i,∑ j,f j i) = r * ∑ i,(x i)^2 := by
    rw [sum_comm]
    simp only [row,←mul_sum]
  apply le_trans (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ i,∑ j,(f i j+f j i)/2 :=
      sum_le_sum (fun i _ => (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum (fun j _ => k i j)))
    _ = _ := by
      simp only [←sum_div,sum_add_distrib,row]
      rw [z,←mul_sum]
      ring

theorem gram_bound (hs : Hᵀ=H) (he : H *ᵥ h=r • h) (hp : ∀ i, 0<h i)
    (hm : ∀ i j, |M i j|≤H i j) (X : Sq I) :
    |Matrix.trace (M * (Xᵀ * X))| ≤ r*Matrix.trace (Xᵀ * X) := by
  rw [←mul_assoc,Matrix.trace_mul_comm,←mul_assoc,Tile148.gram_trace,mul_sum]
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.transpose_apply,sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => schur hs he hp hm (X i)))


theorem gram_pos (X : Sq I) : 0≤Matrix.trace (Xᵀ * X) := by
  rw [Tile148.gram_trace]
  exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))

theorem mass_lower (hs : Uᵀ=U) (hu : U *ᵥ h = u • h) (hn : ∑ i,h i*h i=1) :
    u^2≤Matrix.trace (U*U) := by
  have g := gram_pos (U-u • proj h)
  rw [residual hs hu hn,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,
    proj_norm hn,mul_one] at g
  exact sub_nonneg.mp g

theorem trace_pressure (hs : Uᵀ=U) (hu : U *ᵥ h = u • h) (hn : ∑ i,h i*h i=1)
    (hp : ∀ i,0<h i) (hnn : Positive U) :
    u^2≤Matrix.trace (U*U) ∧
    u^4≤Matrix.trace ((U*U)*(U*U)) ∧
    Matrix.trace ((U*U)*(U*U))≤u^2*Matrix.trace (U*U) := by
  have sym : (U*U)ᵀ=U*U := by rw [Matrix.transpose_mul,hs]
  have ev : (U*U) *ᵥ h = u^2 • h := by
    rw [←Matrix.mulVec_mulVec,hu,Matrix.mulVec_smul,hu,smul_smul,sq]
  have np := positive_mul hnn hnn
  have up := gram_bound sym ev hp (M:=U*U)
    (fun i j => (abs_of_nonneg (np i j)).le) U
  rw [hs] at up
  have lo := mass_lower sym ev hn
  rw [←pow_mul] at lo
  exact ⟨mass_lower hs hu hn,lo,(le_abs_self _).trans up⟩

theorem difference (hs : Hᵀ=H) (he : H *ᵥ h=r • h) (hp : ∀ i, 0<h i)
    (hm : ∀ i j, |M i j|≤H i j)
    (us : Uᵀ=U) (hu : U *ᵥ h = u • h) (hn : ∑ i,h i*h i=1) :
    |Matrix.trace (M*(U*U)) - u^2*Matrix.trace (M*proj h)| ≤
    r*(Matrix.trace (U*U)-u^2) := by
  have p := gram_bound hs he hp hm (U-u • proj h)
  rw [residual us hu hn,mul_sub,Matrix.mul_smul,Matrix.trace_sub,Matrix.trace_sub,
    Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul,proj_norm hn,mul_one] at p
  exact p


theorem trace_gram_product (X Y : Sq I) : 0≤Matrix.trace ((Yᵀ*Y)*(Xᵀ*X)) := by
  have p := gram_pos (Y*Xᵀ)
  rw [Matrix.transpose_mul,Matrix.transpose_transpose] at p
  rw [←mul_assoc,Matrix.trace_mul_comm]
  simpa only [mul_assoc] using p

theorem trace_base (hu : U *ᵥ h = u • h) (hn : ∑ i,h i*h i=1) (us : Uᵀ=U)
    (he : H *ᵥ h=r • h) (hg : ∃ Y : Sq I,H=Yᵀ*Y) :
    u^2*r≤Matrix.trace (H*(U*U)) := by
  obtain ⟨Y,e⟩ := hg
  have b := trace_gram_product (U-u • proj h) Y
  rw [←e,residual us hu hn,mul_sub,Matrix.mul_smul,Matrix.trace_sub,
    Matrix.trace_smul,smul_eq_mul,proj_pair he hn] at b
  exact sub_nonneg.mp b

theorem ratio_aux {A B a s : ℝ} (rp : 0<r) (sp : 0<s)
    (ha : |a|≤r) (hb : s*r≤B)
    (errA : |A-s*a|≤r*(u-s)) (errB : |B-s*r|≤r*(u-s)) :
    |A/B - a/r| ≤ 2*(u-s)/s := by
  have bp := (mul_pos sp rp).trans_le hb
  have e : |A/B-a/r| * B = |(A-s*a)-(a/r)*(B-s*r)| := by
    have k : (A/B-a/r)*B=(A-s*a)-(a/r)*(B-s*r) := by
      rw [sub_mul,div_mul_cancel₀ _ bp.ne']
      field_simp
      ring
    rw [←k,abs_mul,abs_of_pos bp]
  have d : |a/r*(B-s*r)| ≤ r*(u-s) := by
    rw [abs_mul,abs_div,abs_of_pos rp]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one rp).mpr ha)).trans errB
  have f := mul_le_mul_of_nonneg_left hb (abs_nonneg (A/B-a/r))
  rw [e] at f
  rw [le_div_iff sp]
  apply le_of_mul_le_mul_right _ rp
  linarith only [f.trans ((abs_sub _ _).trans (add_le_add errA d))]

theorem trace_ratio (hs : Hᵀ=H) (he : H *ᵥ h=r • h) (hp : ∀ i, 0<h i)
    (hm : ∀ i j, |M i j|≤H i j) (rp : 0<r) (hg : ∃ Y : Sq I,H=Yᵀ*Y)
    (us : Uᵀ=U) (hu : U *ᵥ h = u • h) (hn : ∑ i,h i*h i=1)
    (up : 0<u) (nn : Positive U) :
    let S := Matrix.trace (U*U)
    let F := Matrix.trace ((U*U)*(U*U))
    let B := Matrix.trace (H*(U*U))
    0<B ∧ 0<F ∧
    |Matrix.trace (M*(U*U))/B - Matrix.trace (M*proj h)/r| ≤ 2*(S^2-F)/F := by
  have pt : (proj h)ᵀ=proj h := by ext i j; exact mul_comm _ _
  have c := gram_bound hs he hp hm (proj h)
  rw [pt,proj_square hn,proj_norm hn,mul_one] at c
  have base := trace_base hu hn us he hg
  have d := difference hs he hp hm us hu hn
  have e := difference hs he hp (M:=H) (fun i j =>
    (abs_of_nonneg ((abs_nonneg _).trans (hm i j))).le) us hu hn
  rw [proj_pair he hn] at e
  obtain ⟨s0,lo,hi⟩ := trace_pressure us hu hn hp nn
  have fp := (pow_pos up 4).trans_le lo
  have sp := (pow_pos up 2).trans_le s0
  refine ⟨(mul_pos (pow_pos up 2) rp).trans_le base,fp,?_⟩
  apply le_trans (ratio_aux rp (pow_pos up 2) c base d e)
  rw [div_le_div_iff (pow_pos up 2) fp]
  linarith only [mul_le_mul_of_nonneg_left hi sp.le]

#print axioms trace_ratio
#print axioms trace_pressure
#print axioms difference
#print axioms residual
#print axioms schur
#print axioms gram_bound
end Words153

