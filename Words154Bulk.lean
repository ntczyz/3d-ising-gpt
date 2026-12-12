import Words154

/-! A bulk obstruction for the purity certificate.
    The exponents come from products of two-by-two vertical blocks. -/
open Finset Mirror150
open scoped Matrix BigOperators
noncomputable section
namespace Words154
variable {I J : Type*} [Fintype I] [Fintype J]
variable {a b c d x y k u v : ℝ}

def frob (A : Sq I) := ∑ i,∑ j, (A i j)^2

def Contracts (A : Sq I) (r : ℝ) : Prop :=
  ∀ z : I → ℝ, (∑ i,(∑ j,A i j*z j)^2) ≤ r*frob A*(∑ i,z i^2)

def kron (A : Sq I) (B : Sq J) : Sq (I×J) :=
  fun i j => A i.1 j.1 * B i.2 j.2

theorem local_two (gap : k*(a^2+b^2+c^2+d^2)^2 ≤ (a*d-b*c)^2)
    (x y : ℝ) :
    (a*x+b*y)^2+(c*x+d*y)^2 ≤
    (1-k)*(a^2+b^2+c^2+d^2)*(x^2+y^2) := by
  by_cases h : 0<a^2+b^2+c^2+d^2
  · apply le_of_mul_le_mul_left _ h
    have p := mul_le_mul_of_nonneg_right gap (show 0≤x^2+y^2 by positivity)
    have q := sq_nonneg (a*(a*y-b*x)+c*(c*y-d*x))
    have r := sq_nonneg (b*(a*y-b*x)+d*(c*y-d*x))
    linarith only [p,q,r]
  · clear gap
    have a0 : a=0 := by nlinarith only [h,sq_nonneg b,sq_nonneg c,sq_nonneg d]
    have b0 : b=0 := by nlinarith only [h,sq_nonneg a,sq_nonneg c,sq_nonneg d]
    have c0 : c=0 := by nlinarith only [h,sq_nonneg a,sq_nonneg b,sq_nonneg d]
    have d0 : d=0 := by nlinarith only [h,sq_nonneg a,sq_nonneg b,sq_nonneg c]
    simp [a0,b0,c0,d0]

theorem site (A : Sq Bool)
    (gap : k*(frob A)^2 ≤ (A true true * A false false - A true false * A false true)^2) :
    Contracts A (1-k) := by
  intro z
  have e : frob A = (A true true)^2+(A true false)^2+(A false true)^2+(A false false)^2 := by
    simp only [frob,Fintype.sum_bool]
    ring
  rw [e] at gap ⊢
  simp only [Fintype.sum_bool]
  exact local_two gap _ _

theorem contracts_scale {A : Sq I} (ha : Contracts A u) (s : ℝ) : Contracts (s • A) u := by
  intro z
  simp only [frob,Matrix.smul_apply,smul_eq_mul,mul_assoc,←mul_sum,mul_pow]
  have p := mul_le_mul_of_nonneg_left (ha z) (sq_nonneg s)
  unfold frob at p
  linarith only [p]

theorem contracts_one (A : Sq I) : Contracts A 1 := by
  intro z
  rw [one_mul,frob,sum_mul]
  exact sum_le_sum (fun i _ => sum_mul_sq_le_sq_mul_sq _ _ _)

theorem frob_kron (A : Sq I) (B : Sq J) : frob (kron A B) = frob A * frob B := by
  simp only [frob,kron,Fintype.sum_prod_type,mul_pow]
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [sum_comm,sum_mul]
  simp only [←mul_sum]

theorem contracts_kron {A : Sq I} {B : Sq J} (ha : Contracts A u)
    (hb : Contracts B v) (un : 0≤u) : Contracts (kron A B) (u*v) := by
  intro z
  let W := fun j a => ∑ b,B a b*z (j,b)
  have w (i : I) (a : J) :
      ∑ j,kron A B (i,a) j * z j = ∑ j,A i j*W j a := by
    simp only [Fintype.sum_prod_type,kron,W,mul_sum,mul_assoc]
  have np : 0≤u*frob A := mul_nonneg un
    (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)))
  rw [Fintype.sum_prod_type,frob_kron,Fintype.sum_prod_type (f:=fun i => z i^2)]
  simp only [w]
  rw [sum_comm]
  calc
    _ ≤ ∑ a, u*frob A * ∑ j, (W j a)^2 :=
      sum_le_sum (fun a _ => ha (fun j => W j a))
    _ = u*frob A * ∑ j,∑ a, (W j a)^2 := by rw [←mul_sum,sum_comm]
    _ ≤ u*frob A * ∑ j,v*frob B * ∑ b,z (j,b)^2 :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun j _ => hb (fun b => z (j,b)))) np
    _ = _ := by rw [←mul_sum]; ring



theorem frob_nonneg (A : Sq I) : 0 ≤ frob A :=
  sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))

theorem le_square (bn : 0≤b) (h : a^2≤b^2) : a≤b := by nlinarith

theorem bilinear (A : Sq I) (h : Contracts A u) (un : 0≤u)
    (x y : I → ℝ) :
    (∑ i, x i * ∑ j,A i j*y j) ≤
    Real.sqrt (u*frob A)*Real.sqrt ((∑ i,x i^2)*(∑ j,y j^2)) := by
  have n := sum_nonneg (s:=univ) (f:=fun i => x i^2) (fun _ _ => sq_nonneg _)
  have l := sum_mul_sq_le_sq_mul_sq univ x (fun i => ∑ j,A i j*y j)
  have b := l.trans (mul_le_mul_of_nonneg_left (h y) n)
  apply le_square (by positivity)
  have p := mul_nonneg un (frob_nonneg A)
  rw [mul_pow,Real.sq_sqrt p,Real.sq_sqrt (mul_nonneg n
    (sum_nonneg (fun _ _ => sq_nonneg _)))]
  linarith only [b]

theorem block_pressure (A : Sq (I×J)) (un : 0≤u)
    (block : ∀ i j, Contracts (fun x y => A (i,x) (j,y)) u)
    (h : I×J → ℝ) (hn : ∑ p,h p*h p=1) (up : 0<v)
    (ev : ∀ p, ∑ q,A p q*h q=v*h p) : v^2 ≤ u*frob A := by
  let B := fun ij : I×I => fun x y => A (ij.1,x) (ij.2,y)
  let w := fun i x => h (i,x)
  let mass := fun i => ∑ x,w i x ^2
  let f := fun ij : I×I => Real.sqrt (u*frob (B ij))
  let g := fun ij : I×I => Real.sqrt (mass ij.1*mass ij.2)
  have z : ∑ i,mass i=1 := by
    simpa only [Fintype.sum_prod_type,mass,w,sq] using hn
  have ns (i : I) : 0≤mass i := sum_nonneg (fun _ _ => sq_nonneg _)
  have tr : ∑ p,f p ^2 = u*frob A := by
    simp only [f,Real.sq_sqrt (mul_nonneg un (frob_nonneg _)),←mul_sum]
    apply congrArg (fun a : ℝ => u*a)
    simp only [frob,Fintype.sum_prod_type,B]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
  have nr : ∑ p,g p ^2 = 1 := by
    simp only [g,Real.sq_sqrt (mul_nonneg (ns _) (ns _)),Fintype.sum_prod_type,
      ←mul_sum,z,mul_one]
  have r : v ≤ ∑ p, f p*g p := by
    calc
      _ = ∑ a,h a*∑ b,A a b*h b := by
        simp only [ev,mul_left_comm _ v,←mul_sum,hn,mul_one]
      _ = ∑ ij : I×I, ∑ x,w ij.1 x*∑ y,B ij x y*w ij.2 y := by
        simp only [Fintype.sum_prod_type,w,B,mul_sum]
        apply sum_congr rfl
        intro i _
        rw [sum_comm]
      _ ≤ _ := sum_le_sum (fun ij _ => bilinear _ (block ij.1 ij.2) un _ _)
  have k := sum_mul_sq_le_sq_mul_sq univ f g
  rw [tr,nr,mul_one] at k
  exact (pow_le_pow_left up.le r 2).trans k


theorem one_block (A : Sq Bool) {t L : ℝ} (lp : 0<L)
    (det : A true true * A false false - A true false * A false true=t)
    (b : frob A ≤ L) :
    Contracts A (1-(t/L)^2) := by
  apply site
  rw [det,div_pow]
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left (frob_nonneg A) b 2)
    (show 0≤t^2/L^2 by positivity))
  rw [div_mul_cancel₀ _ (pow_pos lp 2).ne']

theorem obstruction {u w S B C F r z α : ℝ} (sp : 0<S) (rp : 0<r)
    (az : 1≤z*α) (c0 : 0≤C) (bulk : α^2≤C*B)
    (mass : (z*r)^2*B≤2*S) (up : u^2≤w^2) (trace : F≤u^2*S) :
    F/S^2 ≤ 2*w^2*C/r^2 := by
  have q : r^2 ≤ 2*C*S := by
    have a := pow_le_pow_left zero_le_one az 2
    rw [one_pow,mul_pow] at a
    have b := mul_le_mul_of_nonneg_left bulk (sq_nonneg z)
    have p := mul_le_mul_of_nonneg_left (a.trans b) (sq_nonneg r)
    have d := mul_le_mul_of_nonneg_left mass c0
    linarith only [p,d]
  have e := trace.trans (mul_le_mul_of_nonneg_right up sp.le)
  rw [div_le_div_iff (pow_pos sp 2) (pow_pos rp 2)]
  linarith only [mul_le_mul_of_nonneg_right e (sq_nonneg r),
    mul_le_mul_of_nonneg_right q (mul_nonneg (sq_nonneg w) sp.le)]

#print axioms one_block
#print axioms obstruction
#print axioms bilinear
#print axioms block_pressure
#print axioms local_two
#print axioms site
#print axioms contracts_scale
#print axioms contracts_kron
end Words154
