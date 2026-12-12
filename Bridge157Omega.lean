import Bridge157Rotate
open Finset Mirror150 Bridge155 Tile148
open scoped BigOperators Matrix
noncomputable section
namespace Bridge157
variable {I : Type*} [Fintype I] [DecidableEq I] {t : ℝ} {F : Finset (I×I)} {n : ℕ}
local notation "U" => Config I

def update (R : U → Sq (Line U n)) (T : U → Sq (Line U (n+1))) :=
  fun a => blocks R * T a

def overlap (t : ℝ) (F : Finset (I×I)) (O : Sq (Line U (n+1)))
    (T : U → Sq (Line U (n+1))) : Sq (Line U (n+2)) :=
  fun u v => joint t F (u 0) (v 0) *
    ((T (u 0))ᵀ * P t (u 0) n * O * P t (v 0) n * T (v 0)) (Fin.tail u) (Fin.tail v)

theorem grow_omega (h : Ready t F) {R : U → Sq (Line U n)}
    (o : ∀ a, R a * (R a)ᵀ=1) (T : U → Sq (Line U (n+1))) :
    omega t F (update R T) = overlap t F (omega t F R) T := by
  apply cut_ext
  intro x y
  have e : (update R T x)ᵀ * cut (G t F (n+1)) x y * update R T y =
      (T x)ᵀ * rot (blocks R) (cut (G t F (n+1)) x y) * T y := by
    simp only [update,Matrix.transpose_mul,rot,mul_assoc]
  rw [omega,rot_cut,e,rotated_G h _ _ o,Matrix.mul_smul,Matrix.smul_mul]
  ext u v
  simp only [Matrix.smul_apply,smul_eq_mul,cut,overlap,Fin.cons_zero,Fin.tail_cons,mul_assoc]

def Spectral (t : ℝ) (F : Finset (I×I)) (R : U → Sq (Line U n))
    (ev : U → Line U n → ℝ) :=
  (∀ a, R a * (R a)ᵀ=1) ∧
    ∀ a, rot (R a) (S t F a n) = Matrix.diagonal (ev a)

def next (t : ℝ) (c : U) (O : Sq (Line U (n+1))) (ev : U → Line U n → ℝ) :=
  advance t c O (fun a => Matrix.diagonal (ev a))

theorem spectral_step (h : Ready t F) {R : U → Sq (Line U n)}
    {ev : U → Line U n → ℝ} (old : Spectral t F R ev)
    {T : U → Sq (Line U (n+1))} {μ : U → Line U (n+1) → ℝ}
    (ot : ∀ a, T a * (T a)ᵀ=1)
    (diag : ∀ a, rot (T a) (next t a (omega t F R) ev) = Matrix.diagonal (μ a)) :
    Spectral t F (update R T) μ ∧ omega t F (update R T) = overlap t F (omega t F R) T := by
  refine ⟨⟨?_,?_⟩,grow_omega h old.1 T⟩
  · intro a
    rw [update,Matrix.transpose_mul,mul_assoc,←mul_assoc (T a),ot,one_mul,blocks_ortho old.1]
  · intro a
    rw [update,rot_rot,rotated_S h _ old.1]
    simp only [old.2]
    exact diag a

theorem spectral_zero (t : ℝ) (F : Finset (I×I)) :
    Spectral t F (n:=0) (fun _ => 1) (fun _ _ => 1) := by
  constructor
  · simp
  · intro a
    ext u v
    have e := Subsingleton.elim u v
    subst v
    simp [rot,S,L,Corner155.wire,square,rect_zero]

theorem omega_zero (t : ℝ) (F : Finset (I×I)) (x y : Line U 1) :
    omega t F (n:=0) (fun _ => 1) x y = joint t F (x 0) (y 0) := by
  rw [omega,blocks_one,rot,Matrix.transpose_one,one_mul,mul_one]
  simp [G,Y,joint,Corner155.wire,Corner155.kernel,Matrix.diagonal_mul,Matrix.mul_diagonal,
    Fin.prod_univ_succ]

#print axioms grow_omega
#print axioms spectral_zero
#print axioms omega_zero
#print axioms spectral_step
end Bridge157
