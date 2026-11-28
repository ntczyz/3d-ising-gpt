import BranchSum132
import TreeTripod132

namespace BranchPort132
open BranchWeight132 BranchSum132 RodBranch131 RodTransfer131 PowerSeries
open scoped BigOperators
noncomputable section

theorem empty_states : A 0=1 ∧ B 0=0 := by
  have empty : rod 0=∅ := by decide
  simp [A,B,empty,(CubicSupport131.ground ∅).2 rfl]

theorem row (n : ℕ) : TreeTripod132.row (X:S) n=(A n,B n) := by
  induction n with
  | zero => simp [TreeTripod132.row,empty_states]
  | succ n ih => rw [TreeTripod132.row,ih,step_A,step_B,states n]

def port (n : ℕ) := (X^2*A n+B n)*(q n)⁻¹
def limitPort : S := 1-(1-X^2)*root⁻¹
def vertex (x y z : S) := 1+x*y*z

theorem port_mul (n : ℕ) : port n*q n=X^2*A n+B n := by
  rw [port,mul_assoc,inv_unit (q_unit n),mul_one]
theorem port_zero : port 0=X^2 := by
  have h := port_mul 0
  simpa [initial.1,empty_states] using h
theorem port_succ (n : ℕ) : port (n+1)=1-(1-X^2)*(ratio n)⁻¹ := by
  apply cancel (z:=q (n+1)) _ (q_unit _)
  rw [port_mul,sub_mul,one_mul,mul_assoc]
  have h : (ratio n)⁻¹*q (n+1)=q n := by
    rw [←ratio_mul n,←mul_assoc,inv_unit (ratio_unit _),one_mul]
  rw [h,states (n+1),step_A]
  ring

theorem port_constant (n : ℕ) : constantCoeff ℝ (port n)=0 := by
  cases n with
  | zero => simp [port_zero]
  | succ n => simp [port_succ,constantCoeff_inv,ratio_unit]
theorem limit_constant : constantCoeff ℝ limitPort=0 := by
  simp [limitPort,constantCoeff_inv,value_zero]

theorem star (a b c : ℕ) :
    Qarm a b c=q a*q b*q c*vertex (port a) (port b) (port c) := by
  rw [Qarm,TreeTripod132.formal_Q]
  simp only [row,←states,vertex]
  have h : q a*q b*q c*(1+port a*port b*port c)=
      q a*q b*q c+(port a*q a)*(port b*q b)*(port c*q c) := by ring
  rw [h,port_mul,port_mul,port_mul]

theorem gain_star (a b c : ℕ) :
    gain (Qarm a b c)=gain (q a)+gain (q b)+gain (q c)+gain (vertex (port a) (port b) (port c)) := by
  rw [star]
  have hu : constantCoeff ℝ (vertex (port a) (port b) (port c))=1 := by simp [vertex,port_constant]
  simp [gain_mul,q_unit,hu]

def G (t : S) := gain (1+t^3)-3*gain (1+t^2*X^2)+3*gain (1+t*X^4)-gain (1+X^6)

theorem cube_gain (n : ℕ) : gain (cross Qarm 0 n 0 n 0 n)=G (port n) := by
  rw [cross_gain _ BranchSum132.Qunit]
  simp only [corners,gain_star,port_zero,vertex,G]
  ring_nf

theorem inverse_difference (u v : S) (hu : constantCoeff ℝ u=1) (hv : constantCoeff ℝ v=1) :
    u⁻¹-v⁻¹=(v-u)*u⁻¹*v⁻¹ := by
  apply cancel (z:=u*v) _ (by simp [hu,hv])
  calc
    _ = (u⁻¹*u)*v-(v⁻¹*v)*u := by ring
    _ = (v-u)*(u⁻¹*u)*(v⁻¹*v) := by rw [inv_unit hu,inv_unit hv]; ring
    _ = _ := by ring

theorem port_order (n j : ℕ) (h : j≤4*n+10) : (X:S)^j∣port (n+1)-limitPort := by
  have diff : port (n+1)-limitPort =
      (root-ratio n)*(-(1-X^2)*(ratio n)⁻¹*root⁻¹) := by
    rw [port_succ,limitPort]
    calc
      _ = -(1-X^2)*((ratio n)⁻¹-root⁻¹) := by ring
      _ = _ := by rw [inverse_difference _ _ (ratio_unit _) value_zero]; ring
  rw [diff]
  exact dvd_mul_of_dvd_left (remainder n j h) _

end
end BranchPort132
