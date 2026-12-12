import Propagation154
import Channel154Attach
open Mirror150 Tile148 Pauli149 Finset Matrix
open scoped BigOperators
noncomputable section
namespace Contact154
variable {I : Type*} [DecidableEq I] [Fintype I] {t : ℝ} {E : Finset (I × I)}

theorem forward_back (ht : 0<t) (lt : t<1) (E : Finset (I × I)) :
    forward t E * back t E=1 := by
  change V t*scale t E*(undo t E*V t⁻¹)=1
  rw [←mul_assoc,mul_assoc _ (scale _ _),scale_undo ht lt,mul_one,inverse_other ht.ne']

theorem forward_unit (ht : 0<t) (lt : t<1) (E : Finset (I × I)) :
    IsUnit (forward t E) := isUnit_iff_exists.mpr
  ⟨_,forward_back ht lt E,back_forward t ht lt E⟩

def move (t : ℝ) (E : Finset (I × I)) : ℕ → Mat I → Mat I
  | 0, A => A
  | n+1, A => evolve t E (move t E n A)

theorem move_add (t : ℝ) (E : Finset (I × I)) (n : ℕ) (A B : Mat I) :
    move t E n (A+B)=move t E n A+move t E n B := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [move,conjugate,ih,mul_add,add_mul]

theorem move_smul (t : ℝ) (E : Finset (I × I)) (n : ℕ) (r : ℝ) (A : Mat I) :
    move t E n (r • A)=r • move t E n A := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [move,conjugate,ih,mul_smul_comm,smul_mul_assoc]

theorem move_one (ht : 0<t) (lt : t<1) (E : Finset (I × I)) (n : ℕ) :
    move t E n 1=1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [move,ih,conjugate,mul_one,back_forward t ht lt]

theorem move_mul (ht : 0<t) (lt : t<1) (E : Finset (I × I)) (n : ℕ) (A B : Mat I) :
    move t E n (A*B)=move t E n A*move t E n B := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [move,conjugate,ih]
    rw [←mul_assoc _ (back _ _ * move _ _ _ B),←mul_assoc _ (back _ _) (move _ _ _ B),
       mul_assoc _ (forward _ _) (back _ _),forward_back ht lt,mul_one]
    simp only [mul_assoc]

theorem move_pull (ht : 0<t) (lt : t<1) (E : Finset (I × I)) (n : ℕ) (A : Mat I) :
    forward t E ^ n * move t E n A=A * forward t E ^ n := by
  induction n with
  | zero => simp [move]
  | succ n ih =>
    rw [move,conjugate,pow_succ]
    rw [←mul_assoc,←mul_assoc,mul_assoc _ (forward _ _) (back _ _),forward_back ht lt,
      mul_one,ih,mul_assoc]

def normalized {U : Type*} (t : ℝ) (G : Finset (I × I)) (D : U → Mat I) :
    (n : ℕ) → (Fin n → U) → Mat I
  | 0, _ => 1
  | n+1, w => move t G n (D (w 0)) * normalized t G D n (Fin.tail w)

theorem clear {U : Type*} (ht : 0<t) (lt : t<1) (G : Finset (I × I)) (D : U → Mat I)
    (n : ℕ) (w : Fin n → U) :
    Channel154.word (fun s => forward t G * D s) n w =
    (forward t G)^n * normalized t G D n w := by
  induction n with
  | zero => simp [Channel154.word,normalized]
  | succ n ih =>
    rw [Channel154.word,ih,normalized,pow_succ']
    rw [mul_assoc (forward t G) (forward t G ^ n),←mul_assoc (forward t G ^ n),move_pull ht lt]
    simp only [mul_assoc]

#print axioms move_mul
#print axioms move_pull
#print axioms clear
end Contact154
