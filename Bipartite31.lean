import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Ring
noncomputable section
namespace Bipartite31
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Spin (ι : Type*) := ι → Bool
def sg (x : Bool) : ℝ := if x then -1 else 1
def u (a b : ℝ) (x y : Bool) := if x=y then a else b
def flip (c x : Spin ι) : Spin ι := fun i => xor (c i) (x i)
def phase (x : Spin ι) := ∏ i, sg (x i)
def vert (a b : ℝ) (x y : Spin ι) := ∏ i, u a b (x i) (y i)
def oneSite (a b : ℝ) (x c y z : Bool) := u a b x z * sg z * u a b (xor c z) y
theorem one (a b : ℝ) (x c y : Bool) :
    ∑ z, oneSite a b x c y z = (a^2-b^2)*(if x=xor c y then sg x else 0) := by
  cases x <;> cases c <;> cases y <;> simp [Fintype.sum_bool,oneSite,sg,u] <;> ring
theorem signed (a b : ℝ) (c x y : Spin ι) :
    ∑ z : Spin ι, vert a b x z*phase z*vert a b (flip c z) y =
    (a^2-b^2)^(Fintype.card ι)*(if x=flip c y then phase x else 0) := by
  classical
  have split := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset Bool))
    (fun i z => oneSite a b (x i) (c i) (y i) z)
  rw [Fintype.piFinset_univ] at split
  simp only [one] at split
  simp only [vert,phase,flip,← Finset.prod_mul_distrib]
  change (∑ z : Spin ι, ∏ i, oneSite a b (x i) (c i) (y i) (z i)) = _
  rw [←split,Finset.prod_mul_distrib]
  simp only [Finset.prod_const,Finset.card_univ]
  congr 1
  by_cases e : x=flip c y
  · subst x; simp [flip]
  · have n : ∃ i, x i≠xor (c i) (y i) := by
      by_contra! hh; exact e (funext hh)
    obtain ⟨i,hi⟩ := n
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]
    simpa [flip] using (if_neg e).symm
def pairEnergy (x : Spin ι) (e : ι × ι) := sg (x e.1)*sg (x e.2)
def halfWeight (E : List (ι × ι)) (K : ℝ) (x : Spin ι) :=
  Real.exp ((K/2)*(E.map (pairEnergy x)).sum)
theorem horizontal (E : List (ι × ι)) (c x : Spin ι)
    (h : ∀ e ∈ E, c e.1≠c e.2) (K : ℝ) :
    halfWeight E K x*halfWeight E K (flip c x)=1 := by
  have neg : (E.map (pairEnergy (flip c x))).sum = -(E.map (pairEnergy x)).sum := by
    induction E with
    | nil => simp
    | cons e l ih =>
      have _d := h e (List.mem_cons_self _ _)
      have p : pairEnergy (flip c x) e = -pairEnergy x e := by
        unfold pairEnergy flip
        cases a : c e.1 <;> cases b : c e.2 <;> cases x e.1 <;> cases x e.2 <;> simp_all [sg]
      simp [p,ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]
      ring
  simp [halfWeight,←Real.exp_add,neg]
def transfer (E : List (ι × ι)) (K a b : ℝ) (x y : Spin ι) :=
  halfWeight E K x*vert a b x y*halfWeight E K y
theorem physical_pairing (E : List (ι × ι)) (c : Spin ι)
    (h : ∀ e ∈ E, c e.1≠c e.2) (K a b : ℝ) (x y : Spin ι) :
    ∑ z : Spin ι, transfer E K a b x z*phase z*transfer E K a b (flip c z) y =
      (a^2-b^2)^(Fintype.card ι)*(if x=flip c y then phase x else 0) := by
  calc
    _ = (halfWeight E K x*halfWeight E K y)*
        ∑ z : Spin ι, vert a b x z*phase z*vert a b (flip c z) y := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      unfold transfer
      calc
        _ = (halfWeight E K z*halfWeight E K (flip c z))*
            ((halfWeight E K x*halfWeight E K y)*(vert a b x z*phase z*vert a b (flip c z) y)) := by ring
        _ = _ := by rw [horizontal E c z h K,one_mul]
    _ = _ := by
      rw [signed]
      split_ifs with e
      · subst x
        rw [mul_comm (halfWeight E K (flip c y)),horizontal E c y h K,one_mul]
      · ring
theorem flip_twice (c x : Spin ι) : flip c (flip c x)=x := by
  funext i
  cases a : c i <;> cases b : x i <;> simp [flip,a,b]
theorem eigen_partner (E : List (ι × ι)) (c : Spin ι)
    (h : ∀ e ∈ E, c e.1≠c e.2) (K a b l : ℝ) (v : Spin ι → ℝ)
    (eig : ∀ z, ∑ y, transfer E K a b z y * v y = l*v z) (x : Spin ι) :
    l * ∑ z, transfer E K a b x z * (phase z * v (flip c z)) =
      (a^2-b^2)^(Fintype.card ι) * (phase x * v (flip c x)) := by
  classical
  calc
    _ = ∑ z, (transfer E K a b x z * phase z)*
        (∑ y, transfer E K a b (flip c z) y*v y) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      rw [eig]; ring
    _ = ∑ y, (∑ z, transfer E K a b x z*phase z*transfer E K a b (flip c z) y)*v y := by
      simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
      rw [Finset.sum_comm]
    _ = _ := by
      simp_rw [physical_pairing E c h]
      rw [Finset.sum_eq_single (flip c x)]
      · rw [flip_twice,if_pos rfl]; ring
      · intro y _ hy
        have no : x ≠ flip c y := by
          intro e
          exact hy (by rw [e,flip_twice])
        simp [no]
      · simp
theorem ising_scale (K : ℝ) : (Real.exp K)^2-(Real.exp (-K))^2=2*Real.sinh (2*K) := by
  rw [Real.sinh_eq,pow_two,pow_two,←Real.exp_add,←Real.exp_add]
  rw [show K+K=2*K by ring,show -K + -K = -(2*K) by ring]
  ring
theorem ising_partner (E : List (ι × ι)) (c : Spin ι)
    (h : ∀ e ∈ E, c e.1≠c e.2) (K l : ℝ) (v : Spin ι → ℝ)
    (eig : ∀ z, ∑ y, transfer E K (Real.exp K) (Real.exp (-K)) z y * v y = l*v z)
    (x : Spin ι) : l*∑ z, transfer E K (Real.exp K) (Real.exp (-K)) x z*
      (phase z*v (flip c z)) = (2*Real.sinh (2*K))^(Fintype.card ι)*
      (phase x*v (flip c x)) := by
  simpa only [ising_scale] using eigen_partner E c h K _ _ l v eig x
end Bipartite31



