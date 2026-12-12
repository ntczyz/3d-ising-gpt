import Corner158Charge
import Flip158Core
import Bridge158Orthogonal
open Finset Tile148 Mirror150 Bridge155 Corner156 Flip158 Bridge158
open scoped Matrix BigOperators
noncomputable section
namespace Corner158
variable {n : ℕ} {t α : ℝ}

def back (n : ℕ) := ((2:ℝ)^n)⁻¹ • (basis n)ᵀ
def rep (M : Sq (L n)) := back n * M * basis n

theorem undo (n : ℕ) : basis n * back n=1 :=
  Matrix.mul_eq_one_comm.mp (Bridge158.inverse n)

theorem restore (n : ℕ) (v : L n → ℝ) : basis n *ᵥ (back n *ᵥ v)=v := by
  rw [Matrix.mulVec_mulVec,undo,Matrix.one_mulVec]

theorem lift (M : Sq (L n)) (v : L n → ℝ) :
    rep M *ᵥ (back n *ᵥ v)=back n *ᵥ (M *ᵥ v) := by
  rw [rep,←Matrix.mulVec_mulVec,restore,←Matrix.mulVec_mulVec]

theorem rep_mul (B C : Sq (L n)) : rep (B*C)=rep B * rep C := by
  unfold rep
  rw [←mul_assoc (back n*B*basis n),←mul_assoc (back n*B*basis n),mul_assoc (back n*B),
    undo,mul_one,mul_assoc (back n) B]

theorem off {M : Sq (L n)} {b : ℝ} (e : Q b n*M=M*Q b n) {w v : L n}
    (z : eigen b w ≠ eigen b v) : rep M w v=0 := by
  have a : rep (Q b n)=Matrix.diagonal (eigen b) := diagonalized b n
  have p := congrArg (fun B : Sq (L n) => rep B w v) e
  dsimp only at p
  rw [rep_mul,rep_mul,a,Matrix.mul_diagonal,Matrix.diagonal_mul] at p
  apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr z)
  rw [sub_mul,p,mul_comm,sub_self]

theorem square_blocks (t : ℝ) {w v : L n} (ne : amount w ≠ amount v) :
    rep (square (Pauli149.plane t F) (V t) n) w v=0 :=
  off (square_comm t 0 n) (by simpa [eigen] using ne)

theorem charge (ht : 0<t) (lt : t<1) (c : U) {h : L n → ℝ}
    (p : Words155.Pair (dressed t F c n) h α) :
    Q (A c) n *ᵥ h=A c • h :=
  charge_of_comm ht lt c n p (dressed_comm t c n)

theorem support (ht : 0<t) (lt : t<1) (c : U) {h : L n → ℝ}
    (p : Words155.Pair (dressed t F c n) h α) (w : L n) (ne : eigen (A c) w ≠ A c) :
    (back n *ᵥ h) w=0 := by
  have e := lift (Q (A c) n) h
  have a : rep (Q (A c) n)=Matrix.diagonal (eigen (A c)) := diagonalized _ _
  rw [a,charge ht lt c p,Matrix.mulVec_smul] at e
  have k := congrFun e w
  rw [Matrix.mulVec_diagonal,Pi.smul_apply,smul_eq_mul] at k
  apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr ne)
  rw [sub_mul,k,sub_self]

#print axioms rep_mul
#print axioms square_blocks
#print axioms charge
#print axioms support
end Corner158
