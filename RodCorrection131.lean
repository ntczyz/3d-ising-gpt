import FourCubes131

namespace RodCorrection131
open scoped BigOperators
open FourCubes131 Place131 Catalogue131
noncomputable section

def ramp (d n : ℕ) : ℝ := ((n+1-d:ℕ):ℝ)
def mult (x y z a b c : ℕ) := ramp x a*ramp y b*ramp z c
def second (m : ℕ) (f : ℕ → ℝ) := f (m+2)-2*f (m+1)+f m
def rods (m : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :=
  second m (fun a => f a 1 1)+second m (fun b => f 1 b 1)+second m (fun c => f 1 1 c)

theorem linear_ramp (d m : ℕ) : second m (ramp d) = if d=m+2 then 1 else 0 := by
  by_cases low : d≤m+1
  · simp only [second,ramp,if_neg (by omega : d≠m+2)]
    repeat rw [Nat.cast_sub (by omega)]
    push_cast; ring
  · by_cases hit : d=m+2
    · subst d
      simp only [second,ramp,if_pos rfl]
      rw [show m+2+1-(m+2)=1 by omega,show m+1+1-(m+2)=0 by omega,show m+1-(m+2)=0 by omega]
      norm_num
    · simp only [second,ramp,if_neg hit,Nat.sub_eq_zero_of_le (by omega : m+2+1≤d),
        Nat.sub_eq_zero_of_le (by omega : m+1+1≤d),Nat.sub_eq_zero_of_le (by omega : m+1≤d)]
      norm_num

theorem pick (m x y z : ℕ) :
    rods m (mult x y z) =
      (if x=m+2 then 1 else 0)*ramp y 1*ramp z 1 +
      ramp x 1*(if y=m+2 then 1 else 0)*ramp z 1 +
      ramp x 1*ramp y 1*(if z=m+2 then 1 else 0) := by
  rw [←linear_ramp,←linear_ramp,←linear_ramp]
  unfold rods second mult
  ring

theorem rod_diagonal (m : ℕ) :
    delta (fun n => mult (m+2) 1 1 n n n) m=6-(m:ℝ)^2 := by
  simp only [delta,mult,ramp,Nat.add_sub_cancel]
  rw [show m+3+1-(m+2)=2 by omega,show m+2+1-(m+2)=1 by omega,
    show m+1+1-(m+2)=0 by omega,show m+1-(m+2)=0 by omega]
  push_cast; ring

theorem remove (m x y z : ℕ) (a : 0<x) (b : 0<y) (c : 0<z) (cap : x+y+z≤m+4) :
    delta (fun n => mult x y z n n n) m+(m:ℝ)^2*rods m (mult x y z)=6 := by
  rw [pick]
  by_cases hx : x=m+2
  · have hy : y=1 := by omega
    have hz : z=1 := by omega
    subst x; subst y; subst z
    simp only [rod_diagonal,if_pos rfl,if_neg (by omega : 1≠m+2),ramp]
    norm_num
  by_cases hy : y=m+2
  · have ex : x=1 := by omega
    have ez : z=1 := by omega
    subst x; subst y; subst z
    have eqn : (fun n => mult 1 (m+2) 1 n n n)=(fun n => mult (m+2) 1 1 n n n) := by
      funext; unfold mult; ring
    rw [eqn,rod_diagonal]
    simp only [if_pos rfl,if_neg (by omega : 1≠m+2),ramp]
    norm_num
  by_cases hz : z=m+2
  · have ex : x=1 := by omega
    have ey : y=1 := by omega
    subst x; subst y; subst z
    have eqn : (fun n => mult 1 1 (m+2) n n n)=(fun n => mult (m+2) 1 1 n n n) := by
      funext; unfold mult; ring
    rw [eqn,rod_diagonal]
    simp only [if_pos rfl,if_neg (by omega : 1≠m+2),ramp]
    norm_num
  simp only [if_neg hx,if_neg hy,if_neg hz,zero_mul,mul_zero,add_zero]
  simpa only [mult,ramp,Nat.cast_mul] using third x y z m (by omega) (by omega) (by omega)

def energy (k a b c : ℕ) := PowerSeries.coeff ℝ k (Linked131.F CubicSupport131.per (brick a b c))
def corrected (m k : ℕ) := delta (fun n => energy k n n n) m+(m:ℝ)^2*rods m (energy k)

theorem corrected_exact (m k : ℕ) (order : k<4*m+14) :
    corrected m k=18*(CubicBranch130.coeff k:ℝ) := by
  let g := fun (s : Finset Sparse57.Point) (a b c : ℕ) => ((places a b c s).card:ℝ)
  have dist : corrected m k =
      ∑ s∈catalog k,(delta (fun n => g s n n n) m+(m:ℝ)^2*rods m (g s))*Orbit131.weight k s := by
    simp only [corrected,energy,finite_formula,delta,rods,second,g,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,Finset.mul_sum,sub_mul,add_mul,mul_add,mul_sub,mul_assoc]
  rw [dist,show (18:ℝ)*(CubicBranch130.coeff k:ℝ)=6*(3*(CubicBranch130.coeff k:ℝ)) by ring,
    ←ShapeLimit131.bulk,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  obtain ⟨ne,_,cut⟩ := mem_catalog.mp hs
  have pos (f : Sparse57.Point → ℤ) : 0<span s ne f := by
    obtain ⟨p,hp⟩ := ne
    have v := (below hp f).trans (above hp f)
    simp only [span,Int.lt_toNat]; omega
  have counts : g s=mult (span s ne X) (span s ne Y) (span s ne Z) := by
    funext a b c
    simp only [g,places,dif_pos ne,count,mult,ramp,Nat.cast_mul]
  rw [counts,remove _ _ _ _ (pos X) (pos Y) (pos Z) (by omega)]
end
end RodCorrection131
