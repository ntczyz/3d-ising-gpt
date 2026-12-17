import Fields223
set_option autoImplicit false
namespace Release224
open Field223 Finset
open Filter
open scoped Topology
noncomputable section
variable {X V : Type} {n : ℕ}

def Positive (D : X→X→ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n→X) (c : Fin n→ℝ),0≤∑i,∑j,c i*c j*D (x i) (x j)

theorem close {ι : Type} {l : Filter ι} [l.NeBot] (F : ι→X→X→ℝ) (d : X→X→ℝ)
    (p : ∀t, Positive (F t)) (h : ∀x y, Tendsto (fun t => F t x y) l (𝓝 (d x y))) :
    Positive d := by
  intro k x c
  have w : Tendsto (fun t => ∑i,∑j,c i*c j*F t (x i) (x j)) l
      (𝓝 (∑i,∑j,c i*c j*d (x i) (x j))) := by
    apply tendsto_finset_sum
    intro i _
    apply tendsto_finset_sum
    intro j _
    exact tendsto_const_nhds.mul (h _ _)
  exact ge_of_tendsto w (eventually_of_forall fun t=>p t k x c)

variable [DecidableEq V]
def pull (x : Fin n→V) (c : Fin n→ℝ) (v : V) := ∑ i, if v=x i then c i else 0

theorem linearPull (S : Finset V) (x : Fin n→V) (c : Fin n→ℝ)
    (w : ∀ i,x i∈S) (s : V→Bool) :
    linear S (pull x c) s = ∑i,c i*spin s (x i) := by
  simp only [linear,pull,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _=>by rw [sum_ite_eq',if_pos (w i)]

variable [Fintype V]
def mu (S : Finset V) (J : V→V→ℝ) (h:V→ℝ) (s:V→Bool) :=
  weight S J h s / partition S J h

def cov (S : Finset V) (J : V→V→ℝ) (h:V→ℝ) (i j:V) :=
  (∑ s,mu S J h s * spin s i * spin s j) -
  (∑ s,mu S J h s * spin s i)*(∑ s,mu S J h s * spin s j)

theorem secondMoment (S : Finset V) (J : V→V→ℝ) (h : V→ℝ) (x : Fin n→V)
    (c : Fin n→ℝ) (w : ∀ i,x i∈S) :
    variance S J h (pull x c) = ∑i,∑j,c i*c j*cov S J h (x i) (x j) := by
  have m : mean S J h (pull x c) = ∑i,c i*(∑s,mu S J h s*spin s (x i)) := by
    simp only [mean,raw,id_eq,linearPull S x c w,mul_sum,sum_div]
    rw [sum_comm]
    exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>by unfold mu;ring
  have t : raw S J h (pull x c) (fun z=>z^2)/partition S J h =
      ∑i,∑j,c i*c j*(∑s,mu S J h s*spin s (x i)*spin s (x j)) := by
    simp only [raw,linearPull S x c w,sq,sum_mul_sum]
    simp only [mul_sum,sum_div]
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro i _
    rw [sum_comm]
    refine sum_congr rfl fun j _=>sum_congr rfl ?_
    intro s _
    unfold mu
    ring
  rw [variance,t,m,sq (∑i,c i*(∑s,mu S J h s*spin s (x i))),sum_mul_sum]
  simp only [cov,mul_sub,sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>by ring

theorem finite (S : Finset V) (J : V→V→ℝ) (h g : V→ℝ) (ferro : ∀ i j,0≤J i j)
    (dom : ∀i∈S,|g i|≤h i) (e : X→V) (k : ∀x, e x∈S) :
    Positive (fun i j =>cov S J g (e i) (e j)-cov S J h (e i) (e j)) := by
  intro m x c
  have u := (signedField S J h g ferro dom).2 (pull (fun i=>e (x i)) c)
  rw [secondMoment _ _ _ _ _ (fun i=>k _),secondMoment _ _ _ _ _ (fun i=>k _)] at u
  simpa only [mul_sub,sum_sub_distrib] using sub_nonneg.mpr u

#print axioms close
#print axioms linearPull
#print axioms secondMoment
#print axioms finite
end
end Release224
