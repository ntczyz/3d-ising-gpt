import Single154Dual
import Mathlib.LinearAlgebra.Dimension.Constructions
open Tile148 Pauli149 Mirror150 Channel154 IsingPair150 Finset
open scoped Matrix BigOperators
noncomputable section
namespace Single154
variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]

def Safe (L : Sq J) (z : ℝ) :=
  ∃ u : J → ℝ,(∀ i,0<u i) ∧ ∀ i,(L *ᵥ u) i<z*u i

def gap (L : Sq J) (z : ℝ) : (J → ℝ) →ₗ[ℝ] (J → ℝ) where
  toFun u := z • u-L *ᵥ u
  map_add' x y := by
    dsimp only
    rw [smul_add,Matrix.mulVec_add]
    funext i
    simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
    ring
  map_smul' c x := by
    change z • c • x-L *ᵥ (c • x)=c • (z • x-L *ᵥ x)
    rw [Matrix.mulVec_smul,smul_comm z c,smul_sub]

variable {L : Sq J} {z : ℝ}

theorem act_mono (h : ∀ i j,0<L i j) {u v : J → ℝ} (p : ∀ i,u i≤v i) (i : J) :
    (L *ᵥ u) i≤(L *ᵥ v) i := sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (p j) (h i j).le)

theorem act_pos (h : ∀ i j,0<L i j) {u : J → ℝ} (p : ∀ i,0<u i) (i : J) :
    0<(L *ᵥ u) i := sum_pos (fun j _ => mul_pos (h i j) (p j)) univ_nonempty

theorem Safe.maximal (s : Safe L z) (h : ∀ i j,0<L i j)
    {u : J → ℝ} (g : ∀ i,gap L z u i≤0) (j : J) : u j ≤ 0 := by
  obtain ⟨v,p,r⟩ := s
  obtain ⟨i,_,m⟩ := exists_max_image univ (fun k => u k/v k) univ_nonempty
  let c := u i/v i
  have a (k : J) : u k≤(c • v) k := (div_le_iff (p k)).mp (m k (mem_univ _))
  by_contra no
  have cp : 0<c := pos_of_mul_pos_left ((not_le.mp no).trans_le (a j)) (p j).le
  have b := act_mono h a i
  rw [Matrix.mulVec_smul] at b
  have e : c*v i=u i := div_mul_cancel₀ _ (p i).ne'
  have f : z*u i-(L *ᵥ u) i≤0 := g i
  have d : (L *ᵥ u) i ≤ c*(L *ᵥ v) i := b
  linarith only [f,d,mul_lt_mul_of_pos_left (r i) cp,congrArg (fun x => z*x) e]

theorem Safe.bij (s : Safe L z) (h : ∀ i j,0<L i j) : Function.Bijective (gap L z) := by
  have inj : Function.Injective (gap L z) := by
    intro u v e
    have f : gap L z (u-v)=0 := by rw [map_sub,e,sub_self]
    have g : gap L z (v-u)=0 := by rw [map_sub,e,sub_self]
    funext i
    exact le_antisymm
      (sub_nonpos.mp (s.maximal h (u:=u-v) (fun j => (congrFun f j).le) i))
      (sub_nonpos.mp (s.maximal h (u:=v-u) (fun j => (congrFun g j).le) i))
  exact ⟨inj,LinearMap.surjective_of_injective inj⟩

def solve (L : Sq J) (z : ℝ) := Function.invFun (gap L z)

theorem Safe.right (s : Safe L z) (h : ∀ i j,0<L i j) (x : J → ℝ) :
    gap L z (solve L z x)=x := Function.rightInverse_invFun (s.bij h).2 x

theorem Safe.left (s : Safe L z) (h : ∀ i j,0<L i j) (x : J → ℝ) :
    solve L z (gap L z x)=x := Function.leftInverse_invFun (s.bij h).1 x

theorem Safe.positive (s : Safe L z) (h : ∀ i j,0<L i j) (hz : 0<z)
    {x : J → ℝ} (p : ∀ i,0<x i) (i : J) : 0<solve L z x i := by
  let u := solve L z x
  have e : gap L z u=x := s.right h x
  have n : gap L z (-u)= -x := by rw [map_neg,e]
  have a (j) : 0≤u j := neg_nonpos.mp (s.maximal h (u:=-u)
    (fun k => by rw [n];exact neg_nonpos.mpr (p k).le) j)
  have b : 0≤(L *ᵥ u) i := sum_nonneg (fun j _ => mul_nonneg (h i j).le (a j))
  have d : z*u i-(L *ᵥ u) i=x i := congrFun e i
  exact pos_of_mul_pos_right (show 0<z*u i by linarith only [d,b,p i]) hz.le

#print axioms Safe.bij
#print axioms Safe.positive
end Single154
