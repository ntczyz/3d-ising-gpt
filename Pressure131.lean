import JetDisk130
import EvenWall130
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Analysis.SpecificLimits.Basic

namespace Pressure131
open scoped BigOperators
open JetDisk130 RectGas130
noncomputable section

def E (p : Series) := PowerSeries.X * PowerSeries.derivative ℝ p
theorem coeff_E (p : Series) (n : ℕ) : c (E p) n = n*c p n := by
  cases n with
  | zero =>
    simp [E,c,PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    simp only [c,E,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_derivative,Nat.cast_succ,mul_comm]
theorem E_mul (p q : Series) : E (p*q)=E p*q+p*E q := by
  simp only [E,Derivation.leibniz,smul_eq_mul]
  ring
theorem E_sub (p q : Series) : E (p-q)=E p-E q := by simp [E,mul_sub]
theorem E_one : E 1=0 := by simp [E]
theorem E_pow (j : ℕ) : E ((PowerSeries.X : Series)^j)=(j:Series)*PowerSeries.X^j := by
  induction j with
  | zero => simp [E_one]
  | succ n ih =>
    rw [pow_succ,E_mul,ih]
    simp [E,PowerSeries.derivative_X,Nat.cast_succ]
    ring
theorem E_sum {I : Type*} (s : Finset I) (f : I → Series) :
    E (∑ i∈s,f i)=∑ i∈s,E (f i) := by simp [E,Finset.mul_sum]
theorem N_E (d : ℕ) (p : Series) :
    N d radius (E p)≤d*N d radius p := by
  unfold N WallNorm130.size
  simp only [coeff_E,abs_mul,Nat.abs_cast,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_right
  · exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  · positivity

variable (X Y Z : ℕ)
abbrev Q (u : Finset Bond) : Series := (grid X Y Z).Z weights u
def energy (u : Finset Bond) := 2*E (Q X Y Z u)*(Q X Y Z u)⁻¹
theorem energy_identity (u : Finset Bond) :
    energy X Y Z u*Q X Y Z u=2*E (Q X Y Z u) := by
  rw [energy,mul_assoc,inverse_identity,mul_one]

theorem one_site (d : ℕ) (u : Finset Bond) (a : Bond) (ha : a∈u) :
    N d radius (energy X Y Z u-energy X Y Z (u.erase a))≤d/12 := by
  let q := Q X Y Z u
  let p := Q X Y Z (u.erase a)
  let R := q⁻¹*p
  let S := energy X Y Z u-energy X Y Z (u.erase a)
  have rx : R*q=p := by
    dsimp only [R]
    rw [mul_right_comm,inverse_identity,one_mul]
  have tiny : N d radius (1-R)≤1/25 := by
    have h := WienerGas130.defect (jet d radius (by norm_num)) (grid X Y Z) weights cap
      (by norm_num) (true_budget d X Y Z) q⁻¹ u a ha (inverse_identity _ _) (one d radius)
    change N d radius (1-R) ≤ cap-1 at h
    convert h using 1; norm_num
  have eprod : E p=E R*q+R*E q := by rw [←rx,E_mul]
  have qi : q⁻¹*q=1 := inverse_identity _ _
  have eqn : R*S=2*E (1-R) := by
    have lhs : (R*S)*q=2*(R*E q-E p) := by
      dsimp only [S]
      calc
        _=R*((energy X Y Z u)*q)-(energy X Y Z (u.erase a))*(R*q) := by ring
        _=_ := by rw [rx,energy_identity,energy_identity]; ring
    rw [E_sub,E_one,zero_sub]
    calc
      _=q⁻¹*((R*S)*q) := by rw [mul_left_comm,qi,mul_one]
      _=_ := by rw [lhs,eprod]; linear_combination (-2*E R)*qi
  have st : S= (E (1-R)+E (1-R))+(1-R)*S := by rw [←two_mul,←eqn]; ring
  have add := add_bound d radius (by norm_num) (E (1-R)+E (1-R)) ((1-R)*S)
  rw [←st] at add
  have term := (mul_bound d radius (by norm_num) (1-R) S).trans
    (mul_le_mul_of_nonneg_right tiny (nonneg d radius (by norm_num) S))
  have der := (N_E d (1-R)).trans (mul_le_mul_of_nonneg_left tiny (by positivity))
  have twice := add_bound d radius (by norm_num) (E (1-R)) (E (1-R))
  change N d radius S≤_
  linarith only [add,term,twice,der]

theorem delete (d : ℕ) (u : Finset Bond) (t : Finset Bond) (sub : t⊆u) :
    N d radius (energy X Y Z u-energy X Y Z (u\t))≤(t.card:ℝ)*d/12 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [zero]
  | @insert a s ha ih =>
    have ss : s⊆u := (Finset.subset_insert a _).trans sub
    have mem : a∈u\s := Finset.mem_sdiff.mpr ⟨sub (Finset.mem_insert_self _ _),ha⟩
    have split : u\insert a s=(u\s).erase a := by ext; simp [and_left_comm,and_assoc,and_comm]
    have e : energy X Y Z u-energy X Y Z (u\insert a s)=
      (energy X Y Z u-energy X Y Z (u\s))+
      (energy X Y Z (u\s)-energy X Y Z ((u\s).erase a)) := by rw [split]; ring
    rw [e,Finset.card_insert_of_not_mem ha,Nat.cast_add,Nat.cast_one]
    exact (add_bound d radius (by norm_num) _ _).trans (by linarith only [ih ss,one_site X Y Z d (u\s) a mem])

-- The integral of the logarithmic derivative counts every occupied bond once.
theorem total (u : Finset Bond) :
    (∑ a∈u,defectSeries (grid X Y Z) u a)=energy X Y Z u := by
  classical
  let g := grid X Y Z
  let z := Q X Y Z u
  have zz : z⁻¹*z=1 := inverse_identity _ _
  have hit (a : Bond) : defectSeries g u a*z=
      ∑ d : g.Config u, if a∈d.val then 2*(PowerSeries.X : Series)^d.val.card else 0 := by
    rw [defect_identity g u a,←signed_gas]
    unfold WallGas130.Grid.Z
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    by_cases pos : a ∈ d.val <;> simp [marked,weights,pos]
    ring
  have counts (p : g.Config u) : ∑ a∈u,(if a∈p.val then 2*(PowerSeries.X : Series)^p.val.card else 0)=
      2*(p.val.card:Series)*PowerSeries.X^p.val.card := by
    rw [←Finset.sum_filter]
    have f : u.filter (·∈p.val)=p.val := by ext x; simp only [Finset.mem_filter]; exact and_iff_right_of_imp (fun h => p.property.1 h)
    rw [f,Finset.sum_const,nsmul_eq_mul]; ring
  have many : (∑ a∈u,defectSeries g u a)*z=2*E z := by
    rw [Finset.sum_mul]
    simp_rw [hit]
    rw [Finset.sum_comm]
    simp_rw [counts]
    change _=2*E (∑ d : g.Config u,∏ e∈d.val,weights e)
    simp [weights,E_sum,E_pow,Finset.mul_sum,mul_assoc]
  change _=2*E z*z⁻¹
  rw [←many,mul_assoc,mul_comm z,zz,mul_one]

private def indicator (h : Prop) [Decidable h] := if h then 1 else 0
def surface (l : ℕ) := (sites l l l) \ (inside l l l)
theorem surface_bound (l : ℕ) : (surface l).card≤12*(l+1)^2 := by
  classical
  let S := sites l l l
  have f : surface l = S.filter (Tangent l l l) := by ext; simp [surface,inside,S]; tauto
  rw [f,Finset.card_filter]
  change (∑ e∈sites l l l, if Tangent l l l e then (1:ℕ) else 0)≤_
  rw [EvenWall130.sum_sites]
  let v := fun j k : ℕ => indicator (j=0)+indicator (j=l)+indicator (k=0)+indicator (k=l)
  have hx (i j k : ℕ) : (if Tangent l l l (.x i j k) then 1 else 0)≤v j k := by
    simp only [v,indicator,Tangent]; split_ifs <;> omega
  have hy (i j k : ℕ) : (if Tangent l l l (.y i j k) then 1 else 0)≤v i k := by
    simp only [v,indicator,Tangent]; split_ifs <;> omega
  have hz (i j k : ℕ) : (if Tangent l l l (.z i j k) then 1 else 0)≤v i j := by
    simp only [v,indicator,Tangent]; split_ifs <;> omega
  have sum3 (n m k : ℕ) (a b : ℕ→ℕ→ℕ→ℕ) (h : ∀ i j t,a i j t≤b i j t) :
      (∑ i∈Finset.range n,∑ j∈Finset.range m,∑ t∈Finset.range k,a i j t)≤
      ∑ i∈Finset.range n,∑ j∈Finset.range m,∑ t∈Finset.range k,b i j t :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun t _ => h i j t)))
  refine (add_le_add (add_le_add (sum3 _ _ _ _ _ hx) (sum3 _ _ _ _ _ hy))
    (sum3 _ _ _ _ _ hz)).trans ?_
  simp [v,indicator,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul,mul_add,mul_ite,ite_mul]
  nlinarith

theorem surface_energy (d l : ℕ) :
    N d radius (energy l l l (sites l l l)-energy l l l (inside l l l)) ≤ (d:ℝ)*(l+1)^2 := by
  classical
  have sub : inside l l l⊆sites l l l := Finset.filter_subset _ _
  have eqn : (sites l l l) \ surface l=inside l l l := by
    ext x
    simp only [surface,Finset.mem_sdiff]; tauto
  have h:=delete l l l d (sites l l l) (surface l) (Finset.sdiff_subset _ _)
  rw [eqn] at h
  have c : ((surface l).card:ℝ)≤12*((l:ℝ)+1)^2 := by exact_mod_cast surface_bound l
  exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_right c (show (0:ℝ)≤d by positivity)])

end
end Pressure131




