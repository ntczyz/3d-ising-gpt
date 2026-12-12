import Bridge155Split
import Bridge155Rank
open scoped Matrix BigOperators
open Finset Mirror150 Tile148 Contact154 Pauli149
noncomputable section
namespace Bridge155
variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}

theorem Full.tr {A : Sq X} (ha : Full A) : Full Aᵀ := by
  have inj : Function.Injective A.mulVecLin := by
    intro c d e
    change A *ᵥ c = A *ᵥ d at e
    have z : A *ᵥ (c-d) = 0 := by rw [Matrix.mulVec_sub,e,sub_self]
    exact sub_eq_zero.mp (funext (ha (c-d) (fun i => congrFun z i)))
  intro c z i
  have ze : Aᵀ *ᵥ c=0 := funext z
  obtain ⟨x,hx⟩ := LinearMap.injective_iff_surjective.mp inj (Pi.single i 1)
  change A *ᵥ x = _ at hx
  have eq := Matrix.dotProduct_mulVec c A x
  rw [hx,Matrix.dotProduct_single,mul_one,←Matrix.mulVec_transpose,ze,Matrix.zero_dotProduct] at eq
  exact eq

theorem Full.mul {A B : Sq X} (ha : Full A) (hb : Full B) : Full (A*B) := by
  intro c z
  have ze : (A*B) *ᵥ c = 0 := funext z
  rw [←Matrix.mulVec_mulVec] at ze
  exact hb c (ha _ (fun i => congrFun ze i))

theorem Full.right {A B : Sq X} (hab : Full (A*B)) : Full B := by
  intro c z
  have ze : B *ᵥ c=0 := funext z
  have zz : (A*B) *ᵥ c=0 := by rw [←Matrix.mulVec_mulVec,ze,Matrix.mulVec_zero]
  exact hab c (fun i => congrFun zz i)

theorem Full.diag {d : X → ℝ} (hd : ∀ x,d x ≠ 0) : Full (Matrix.diagonal d) := by
  intro c z i
  have e := z i
  simp [Matrix.diagonal] at e
  exact e.resolve_left (hd _)

def triangle (D : X → ℝ) (V : X → X → ℝ) (s : X) (h : Line X (n+2) → ℝ) :
    Sq (Line X (n+1)) := fun u d => tri D V s (n+1) u d h

theorem weighted_matrix (D : X → ℝ) (V : X → X → ℝ) (s : X) (h : Line X (n+2) → ℝ) :
    (fun u v : Line X (n+1) => weighted D V u v h) =
      triangle D V s (fun _ => 1) * Matrix.diagonal (fun d => ∏ i,D (d i)) *
      (triangle D V s h)ᵀ := by
  funext u v
  rw [weighted_split D V s, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply,triangle]

variable {I : Type*} [Fintype I] [DecidableEq I] {t : ℝ}
local notation "U" => Config I

theorem free_full (ht : 0<t) (lt : t<1) (F : Finset (I×I)) (s : U) (n : ℕ) :
    Full (triangle (plane t F) (V t) s (n:=n) (fun _ => 1)) := by
  have hf : Full (fun u v : Line U (n+1) => weighted (plane t F) (V t) u v (fun _ => 1)) := by
    intro c z
    simp only [weighted,mul_one] at z
    exact rect_independent ht lt F (le_refl (n+1)) c z
  rw [weighted_matrix _ _ s] at hf
  exact hf.right.tr

theorem weighted_full (ht : 0<t) (lt : t<1) (F : Finset (I×I)) (s : U)
    (h : Line U (n+2) → ℝ)
    (hh : Full (fun a d => tri (plane t F) (V t) s (n+1) a d h)) :
    Full (fun u v => weighted (plane t F) (V t) (n:=n) u v h) := by
  rw [weighted_matrix _ _ s]
  exact ((free_full ht lt F s n).mul
    (Full.diag fun d => prod_ne_zero_iff.mpr fun _ _ => plane_ne t ht lt F _)).mul hh.tr

#print axioms Full.tr
#print axioms weighted_matrix
#print axioms free_full
#print axioms weighted_full
end Bridge155
