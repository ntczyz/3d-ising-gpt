import Single154Pair
open Tile148 Pauli149 Mirror150 Channel154 Finset
open scoped Matrix BigOperators
noncomputable section
namespace Single154
variable {J : Type*} [Fintype J] [DecidableEq J]

def Eig (X : Sq J) (z : ℝ) (u : J → ℝ) := X *ᵥ u=z • u
def Root (X : Sq J) (z : ℝ) := 0<z ∧ ∃ u, (∀ i,0<u i) ∧ Eig X z u

def Pair (t : ℝ) (A : Bit → Sq J) (z : ℝ) (u v : J → ℝ) :=
  (z • u=r t • (A plus *ᵥ u)+s t • (A minus *ᵥ v)) ∧
  (z • v=s t • (A plus *ᵥ u)+r t • (A minus *ᵥ v))

theorem eig_pair (t : ℝ) (A : Bit → Sq J) (z : ℝ) (b : Bit × J → ℝ) :
    Eig (transfer (V t) A) z b ↔ Pair t A z (sub b plus) (sub b minus) := by
  obtain ⟨e,f,g,h⟩ := entries t
  have l := action t A b plus
  have m := action t A b minus
  rw [e,f] at l
  rw [g,h] at m
  constructor
  · intro eq
    unfold Eig at eq
    rw [eq] at l m
    exact ⟨l,m⟩
  rintro ⟨p,q⟩
  funext ⟨a,i⟩
  rcases casesBit a with rfl|rfl
  · exact congrFun (l.trans p.symm) i
  · exact congrFun (m.trans q.symm) i

theorem root_pair (t : ℝ) (A : Bit → Sq J) (z : ℝ) :
    Root (transfer (V t) A) z ↔
      0<z ∧ ∃ u v,(∀ i,0<u i) ∧ (∀ i,0<v i) ∧ Pair t A z u v := by
  constructor
  · rintro ⟨hz,b,hb,p⟩
    exact ⟨hz,sub b plus,sub b minus,fun i => hb _,fun i => hb _,(eig_pair _ _ _ _).mp p⟩
  rintro ⟨hz,u,v,hu,hv,p⟩
  refine ⟨hz,stack u v,?_,(eig_pair _ _ _ _).mpr p⟩
  intro i
  unfold stack
  split
  · apply hv
  apply hu

def Pencil (t : ℝ) (A : Bit → Sq J) (z : ℝ) (u : J → ℝ) :=
  z^2 • u = (r t*z) • ((A plus+A minus) *ᵥ u)-t • ((A minus*A plus) *ᵥ u)

def Guard (t : ℝ) (A : Bit → Sq J) (z : ℝ) (u : J → ℝ) :=
  ∀ i, t*(A plus *ᵥ u) i < r t*z*u i

def Aux (t : ℝ) (A : Bit → Sq J) (z : ℝ) (u v : J → ℝ) :=
  (s t*z) • v=(r t*z) • u-t • (A plus *ᵥ u)

theorem Pair.aux {t z : ℝ} {A : Bit → Sq J} {u v : J → ℝ} (p : Pair t A z u v) :
    Aux t A z u v := by
  unfold Aux
  rw [←smul_smul,←smul_smul,p.1,p.2]
  funext i
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
  exact eliminate _ _ _

theorem reduce {t z : ℝ} {A : Bit → Sq J} {u v : J → ℝ} (hz : z≠0)
    (h : Aux t A z u v) :
    Pencil t A z u ↔ z • u=r t • (A plus *ᵥ u)+s t • (A minus *ᵥ v) := by
  have e := congrArg (fun x => A minus *ᵥ x) h
  simp only [Matrix.mulVec_smul,Matrix.mulVec_sub,Matrix.mulVec_mulVec] at e
  unfold Pencil
  rw [Matrix.add_mulVec,smul_add,add_sub_assoc,←e]
  have p : (r t*z) • (A plus *ᵥ u)+(s t*z) • (A minus *ᵥ v) =
      z • (r t • (A plus *ᵥ u)+s t • (A minus *ᵥ v)) := by
    rw [smul_add,smul_smul,smul_smul,mul_comm z,mul_comm z]
  rw [p,sq,←smul_smul]
  exact (smul_right_injective _ hz).eq_iff

theorem rebuild {t z : ℝ} {A : Bit → Sq J} {u v : J → ℝ} (hz : z≠0) (lt : t<1)
    (h : Aux t A z u v) (q : Pencil t A z u) : Pair t A z u v := by
  have e := (reduce hz h).mp q
  refine ⟨e,?_⟩
  apply smul_right_injective _ (spos lt).ne'
  dsimp only
  unfold Aux at h
  rw [smul_smul,h,←smul_smul,e]
  funext i
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
  exact (eliminate _ _ _).symm

def recover (t : ℝ) (A : Bit → Sq J) (z : ℝ) (u : J → ℝ) :=
  (s t*z)⁻¹ • ((r t*z) • u-t • (A plus *ᵥ u))

theorem root_pencil {t : ℝ} (lt : t<1) (A : Bit → Sq J) (z : ℝ) :
    Root (transfer (V t) A) z ↔
      0<z ∧ ∃ u,(∀ i,0<u i) ∧ Pencil t A z u ∧ Guard t A z u := by
  rw [root_pair]
  constructor
  · rintro ⟨hz,u,v,hu,hv,p⟩
    refine ⟨hz,u,hu,(reduce hz.ne' p.aux).mpr p.1,?_⟩
    intro i
    have e := congrFun p.aux i
    simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul] at e
    exact sub_pos.mp (e ▸ mul_pos (mul_pos (spos lt) hz) (hv i))
  rintro ⟨hz,u,hu,q,g⟩
  have h := mul_pos (spos lt) hz
  have e : Aux t A z u (recover t A z u) := by
    unfold Aux recover
    rw [smul_smul,mul_inv_cancel h.ne',one_smul]
  exact ⟨hz,u,recover t A z u,hu,fun i => mul_pos (inv_pos.mpr h) (sub_pos.mpr (g i)),
    rebuild hz.ne' lt e q⟩

#print axioms eig_pair
#print axioms root_pair
#print axioms reduce
#print axioms rebuild
#print axioms root_pencil
end Single154
