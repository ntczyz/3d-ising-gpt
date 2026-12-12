import Rayleigh150
import OrbitPhysical149
open Finset Filter Tile148 Pauli149 OrbitInsert149
open scoped BigOperators Matrix Topology
noncomputable section
namespace IsingPair150
variable {I : Type*} [Fintype I] [DecidableEq I]

structure PositivePair (t q : ℝ) (E : Finset (I × I)) (α : ℝ) (v : Config I → ℝ) : Prop where
  root : 0<α
  positive : ∀ i, 0<v i
  unit : (∑ i, v i*v i)=1
  eigen : ∀ i, act i v (T t q E)=α*v i

theorem exists_pair (t q : ℝ) (ht : 0<t) (lt : t<1) (hq : 0<q) (E : Finset (I × I)) :
    ∃ α v, PositivePair t q E α v := by
  have symm : ∀ i j, T t q E i j=T t q E j i := fun i j =>
    congrArg (fun A : Mat I => A j i) (T_symmetric t q E)
  obtain ⟨α,v,ha,pv,hv,eig⟩ :=
    Perron150.positive_pair (fun i j => T t q E i j) symm (T_positive t q ht lt hq E) plus
  exact ⟨α,v,ha,pv,hv,eig⟩

theorem single_pair {t q α β : ℝ} {E : Finset (I × I)} {v w : Config I → ℝ}
    (ht : 0<t) (lt : t<1) (hq : 1≤q)
    (p : PositivePair t q E α v) (r : PositivePair t q E β w) : α=β ∧ v=w := by
  have inner (x y : Config I → ℝ) (z : ℝ) (h : PositivePair t q E z y) :
      Perron150.bil (fun i j => T t q E i j) x y = z * ∑ i, x i*y i := by
    unfold Perron150.bil
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [mul_assoc,←mul_sum]
    change x i * act i y (T t q E)=_
    rw [h.eigen,mul_left_comm]
  have symm : ∀ i j, T t q E i j=T t q E j i := fun i j =>
    congrArg (fun A : Mat I => A j i) (T_symmetric t q E)
  have eq := Perron150.symmetric symm w v
  rw [inner _ _ _ p,inner _ _ _ r,show (∑ i, w i*v i)=(∑ i, v i*w i) from
    sum_congr rfl fun i _ => mul_comm _ _] at eq
  have h := mul_right_cancel₀ (show (∑ i, v i*w i) ≠ 0 from
    (sum_pos' (fun i _ => (mul_pos (p.positive i) (r.positive i)).le)
      ⟨plus,mem_univ _,mul_pos (p.positive _) (r.positive _)⟩).ne') eq
  subst β
  have a := (ordinary _ _ _ ht lt hq p.root E v p.positive p.unit p.eigen).2
  have b := (ordinary _ _ _ ht lt hq r.root E w r.positive r.unit r.eigen).2
  refine ⟨rfl,?_⟩
  funext i
  have e : v i * v i = w i * w i := tendsto_nhds_unique (a i i) (b i i)
  nlinarith [p.positive i,r.positive i]

theorem all_moments (t q : ℝ) (ht : 0<t) (lt : t<1) (hq : 1≤q) (E : Finset (I × I)) :
    ∃ α v, PositivePair t q E α v ∧
      (∀ β w, PositivePair t q E β w → α=β ∧ v=w) ∧
      ∀ (a b : List I) (d : ℕ),
        cov (α⁻¹ • T t q E) (projector v) a b d =
          connectedSum (((q^E.card/α)*(q^E.card/α)) • Mirror149.P t q E)
            (projector v) a b d ∧
        0 ≤ cov (α⁻¹ • T t q E) (projector v) a b d := by
  obtain ⟨α,v,p⟩ := exists_pair t q ht lt (by linarith) E
  exact ⟨α,v,p,fun _ _ r => single_pair ht lt hq p r,
    connected_ising _ _ _ ht lt hq p.root E v p.positive p.unit p.eigen⟩

#print axioms exists_pair
#print axioms single_pair
#print axioms all_moments
end IsingPair150

