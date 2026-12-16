import Good199
import Mathlib.RingTheory.PowerSeries.Inverse

namespace Series199
open PowerSeries
noncomputable section

/-- Here X=sech(h)^2/4, and a+b=1, a*b=X. -/
def Witness (a b u v : S) :=
  NN (u*v) ∧ ∃ i : S, (a*u+b*v)*i=1 ∧ NN i ∧ NN ((u+v)*i)

theorem grow {a b u v : S} (hab : a+b=1) (hy : a*b=X) (old : Witness a b u v)
    (q : ℝ) (hq : 0≤q) (lq : q≤1) : Witness a b (u*(a+C ℝ q*b)) (v*(b+C ℝ q*a)) := by
  obtain ⟨uv,i,hi,ni,ri⟩ := old
  have qp := con hq
  have qm : NN (1-C ℝ q) := by simpa using con (sub_nonneg.mpr lq)
  have e : u*(a+C ℝ q*b)*(v*(b+C ℝ q*a))=u*v*(C ℝ q+X*(1-C ℝ q)^2) := by
    rw [←hy]
    linear_combination (u*v*C ℝ q*(a+b+1))*hab
  refine ⟨e.symm ▸ mul uv (add qp (mul x (pow qm 2))),?_⟩
  let g := (1-C ℝ q)*((u+v)*i)
  have ng : NN g := mul qm ri
  let j := (1-X*g)⁻¹
  have hj : (1-X*g)*j=1 := PowerSeries.mul_inv_cancel _ (by simp)
  have nj := divideX hj ng one
  refine ⟨i*j,?_,mul ni nj,?_⟩
  · have k : (a*(u*(a+C ℝ q*b))+b*(v*(b+C ℝ q*a)))*i=1-X*g := by
      dsimp only [g]
      rw [←hy]
      linear_combination (a*u+b*v)*i*hab+hi
    rw [←mul_assoc,k,hj]
  · have k : (u*(a+C ℝ q*b)+v*(b+C ℝ q*a))*i = C ℝ q*((u+v)*i)+(1-C ℝ q) := by
      linear_combination C ℝ q*(u+v)*i*hab+(1-C ℝ q)*hi
    rw [←mul_assoc,k]
    exact mul (add (mul qp ri) qm) nj

def arm (a b : S) : List ℝ → S
  | [] => 1
  | q::qs => arm a b qs*(a+C ℝ q*b)

theorem star {a b : S} (hab : a+b=1) (hy : a*b=X) (qs : List ℝ)
    (p : ∀ q ∈ qs,0≤q ∧ q≤1) : Witness a b (arm a b qs) (arm b a qs) := by
  induction qs with
  | nil =>
    simp only [Witness,arm,mul_one]
    exact ⟨one,1,by simpa using hab,one,by simpa using add one one⟩
  | cons q qs ih =>
    obtain ⟨h,l⟩ := p q (by simp)
    exact grow hab hy (ih (fun z hz => p z (by simp [hz]))) q h l

theorem central {a b u v F : S} (hy : a*b=X) (ready : Witness a b u v)
    (q : ℝ) (hq : 0≤q) (lq : q≤1)
    (eq : ((a*u)^2+(b*v)^2+2*C ℝ q*(a*u)*(b*v))*F=4*C ℝ q*(a*u)*(b*v)) : Good F := by
  obtain ⟨uv,i,hi,ni,_⟩ := ready
  have qm : NN (1-C ℝ q) := by simpa using con (sub_nonneg.mpr lq)
  have two : NN 2 := by simpa using con (by norm_num : (0:ℝ)≤2)
  have four : NN 4 := by simpa using con (by norm_num : (0:ℝ)≤4)
  let g := 2*(1-C ℝ q)*(u*v)*i^2
  let e := 4*C ℝ q*(u*v)*i^2
  have ng : NN g := mul (mul (mul two qm) uv) (pow ni 2)
  have ne : NN e := mul (mul (mul four (con hq)) uv) (pow ni 2)
  have f : (1-X*g)*F=X*e := by
    dsimp only [g,e]
    rw [←hy]
    linear_combination i^2*eq - F*((a*u+b*v)*i+1)*hi
  refine ⟨divideX f ng (mul x ne),?_⟩
  have k := congrArg (constantCoeff ℝ) f
  simpa using k

theorem mirrorStar {a b F : S} (hab : a+b=1) (hy : a*b=X) (qs : List ℝ)
    (p : ∀ q ∈ qs,0≤q ∧ q≤1) (q : ℝ) (hq : 0≤q) (lq : q≤1)
    (eq : let u := a*arm a b qs
          let v := b*arm b a qs
          (u^2+v^2+2*C ℝ q*u*v)*F=4*C ℝ q*u*v) : Good F :=
  central hy (star hab hy qs p) q hq lq eq

#print axioms grow
#print axioms star
#print axioms central
#print axioms mirrorStar
end
end Series199
