import Single154Graph
import IsingPair150
open Tile148 Pauli149 Mirror150 Channel154 IsingPair150 Finset
open scoped Matrix BigOperators
noncomputable section
namespace Single154
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {q t : ℝ}

theorem conjugate (hq : 0<q) (hc : compatible q t) (E : Finset (I×I))
    (b : Config I → ℝ) (x : Config I) :
    (T t q E *ᵥ (fun y => half q E y*b y)) x =
      half q E x * (scale q E * (forward t E *ᵥ b) x) := by
  simp only [T,forward,Matrix.mulVec,Matrix.dotProduct,Matrix.mul_diagonal,
    Matrix.diagonal_mul,mul_sum]
  apply sum_congr rfl
  intro y _
  have e : half q E y ^ 2 = scale q E*plane t E y :=
    (half_square q hq E y).trans (plane_scale _ _ hc E y)
  linarith only [congrArg (fun a : ℝ => half q E x*V t x y*b y*a) e]

theorem forward_eig (hq : 0<q) (hc : compatible q t) (E : Finset (I×I))
    (z : ℝ) (b : Config I → ℝ) :
    Eig (forward t E) z b ↔ Eig (T t q E) (scale q E*z) (fun i => half q E i*b i) := by
  constructor
  · intro h
    funext x
    rw [conjugate hq hc]
    unfold Eig at h
    rw [h]
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  intro h
  funext x
  have e := congrFun h x
  rw [conjugate hq hc] at e
  simp only [Pi.smul_apply,smul_eq_mul] at e ⊢
  have hp : 0<scale q E := by unfold scale; positivity
  apply mul_left_cancel₀ (mul_pos (half_pos q hq E x) hp).ne'
  linarith only [e]

theorem value (hq : 0<q) (hc : compatible q t) (E : Finset (I×I)) (z α : ℝ)
    (v : Config I → ℝ) (p : PositivePair t q E α v) :
    Root (forward t E) z ↔ scale q E*z=α := by
  have hp : 0<scale q E := by unfold scale; positivity
  constructor
  · rintro ⟨_,b,pb,eb⟩
    let w := fun i => half q E i*b i
    have ew := (forward_eig hq hc E z b).mp eb
    have ev : Eig (T t q E) α v := funext p.eigen
    have h : (∑ i,v i * (T t q E *ᵥ w) i) = ∑ j,(T t q E *ᵥ v) j*w j := by
      unfold Matrix.mulVec Matrix.dotProduct
      simp only [mul_sum,sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro i _
      have e : T t q E i j=T t q E j i :=
        congrArg (fun A : Mat I => A j i) (Mirror150.symmetric t q E)
      rw [e]
      ring
    change Eig (T t q E) (scale q E*z) w at ew
    unfold Eig at ev ew
    rw [ev,ew] at h
    have inner : 0<∑ i,v i*w i :=
      sum_pos (fun i _ => mul_pos (p.positive i) (mul_pos (half_pos q hq E i) (pb i))) univ_nonempty
    apply mul_right_cancel₀ inner.ne'
    rw [mul_sum,mul_sum]
    simpa only [Pi.smul_apply,smul_eq_mul,mul_left_comm (v _) (scale q E),mul_left_comm (v _) z,mul_assoc] using h
  intro h
  refine ⟨pos_of_mul_pos_right (h.symm ▸ p.root) hp.le,fun i => v i/half q E i,
    fun i => div_pos (p.positive i) (half_pos q hq E i),?_⟩
  apply (forward_eig hq hc _ _ _).mpr
  rw [h,show (fun i => half q E i*(v i/half q E i))=v by
    funext i;exact mul_div_cancel₀ _ (half_pos q hq E i).ne']
  exact funext p.eigen

theorem perron (ht : 0<t) (lt : t<1) (hq : 0<q) (hc : compatible q t)
    (G : Finset (J×J)) (i : J) :
    ∃ α v,PositivePair t q (contactGraph G i) α v ∧
      ∀ z : ℝ,
        (Root (even t (contactPort t G i) invert) z ↔ scale q (contactGraph G i)*z=α) ∧
        ((0<z ∧ ∃ u,(∀ k,0<u k) ∧ Pencil t (contactPort t G i) z u ∧
          Guard t (contactPort t G i) z u) ↔ scale q (contactGraph G i)*z=α) := by
  obtain ⟨α,v,h⟩ := exists_pair t q ht lt hq (contactGraph G i)
  refine ⟨α,v,h,fun z => ?_⟩
  have d := value hq hc _ z α v h
  have e := ports_root t (contactGraph G i) z
  rw [port_eq] at e
  exact ⟨e.symm.trans d,(single_root lt G i z).symm.trans d⟩

theorem general_perron (ht : 0<t) (lt : t<1) (hq : 0<q) (hc : compatible q t)
    (E : Finset ((Unit⊕J)×(Unit⊕J))) :
    ∃ α v,PositivePair t q E α v ∧
      ∀ z : ℝ,Root (even t (ports t E) invert) z ↔ scale q E*z=α := by
  obtain ⟨α,v,h⟩ := exists_pair t q ht lt hq E
  exact ⟨α,v,h,fun z => (ports_root t E z).symm.trans (value hq hc _ z α v h)⟩

#print axioms conjugate
#print axioms value
#print axioms perron
#print axioms general_perron
end Single154
