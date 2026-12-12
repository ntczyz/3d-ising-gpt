import Words158Split
import Words158Jacobi
open Matrix Mirror150
open scoped Matrix BigOperators
noncomputable section
namespace Words158
variable {X : Type*} [Fintype X] [DecidableEq X]
variable {P Q F A B : Sq X} {r s t : ℝ}

def loss (H F : Sq X) (i : X) := tau H F-shiftOne H F i 1
def read (H F : Sq X) : Sq X := fun i j => Real.sqrt (delta H F i j)/tau H F

theorem loss_eq {H F R : Sq X} (k : Works H F R) (i : X) :
    loss H F i=tau H F*R i i := by
  rw [loss,one_shift k]
  ring

theorem pair_work (l : r^2-s^2=t)
    (a : Works P (t • F) A) (b : Works Q ((-t) • F) B) :
    Works (coupled r s P Q) (block F (-F)) (coupled r s A B) := by
  apply dressed_works
  rw [sign_cancel,l,show s^2-r^2 = -t by linarith]
  exact block_works a b

theorem bottom (r s : ℝ) (A B : Sq X) (i j : X) :
    coupled r s A B (.inr i) (.inr j)=s^2*A i j+r^2*B i j := by
  rw [expand,fromBlocks_apply₂₂,blend,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply]
  rfl

theorem one_closed (l : r^2-s^2=t)
    (a : Works P (t • F) A) (b : Works Q ((-t) • F) B) (i : X) :
    loss (coupled r s P Q) (block F (-F)) (.inr i) =
      s^2*tau Q ((-t) • F)*loss P (t • F) i +
      r^2*tau P (t • F)*loss Q ((-t) • F) i := by
  rw [loss_eq (pair_work l a b),bottom,loss_eq a,loss_eq b,signed_split l]
  ring

theorem couple_sym (sa : Aᵀ=A) (sb : Bᵀ=B) (r s : ℝ) :
    (coupled r s A B)ᵀ=coupled r s A B := by
  have e : (mix (X:=X) r s)ᵀ=mix r s := by
    simp [mix,fromBlocks_transpose]
  have u : (block A B)ᵀ=block A B := by
    simp [block,fromBlocks_transpose,sa,sb]
  rw [coupled,Matrix.transpose_mul,Matrix.transpose_mul,e,u,mul_assoc]

theorem square_law (x y a b : ℝ) :
    ((x*a+y*b)^2-x^2*a^2-y^2*b^2)^2=4*x^2*y^2*a^2*b^2 := by ring

theorem two_closed (l : r^2-s^2=t)
    (a : Works P (t • F) A) (b : Works Q ((-t) • F) B)
    (sa : Aᵀ=A) (sb : Bᵀ=B) (i j : X) :
    let x := s^2*tau Q ((-t) • F)
    let y := r^2*tau P (t • F)
    let d := delta P (t • F) i j
    let e := delta Q ((-t) • F) i j
    (delta (coupled r s P Q) (block F (-F)) (.inr i) (.inr j)-x^2*d-y^2*e)^2 =
      4*x^2*y^2*d*e := by
  dsimp only
  rw [jacobi (pair_work l a b) (couple_sym sa sb r s),jacobi a sa,jacobi b sb,
    bottom,signed_split l]
  rw [show tau P (t • F)*tau Q ((-t) • F)*(s^2*A i j+r^2*B i j) =
    (s^2*tau Q ((-t) • F))*(tau P (t • F)*A i j) +
    (r^2*tau P (t • F))*(tau Q ((-t) • F)*B i j) by ring]
  exact square_law _ _ _ _

theorem read_eq {H F R : Sq X} (k : Works H F R) (h : Rᵀ=R)
    (p : 0<tau H F) (pos : ∀ i j,0≤R i j) : read H F=R :=
  funext fun i => funext fun j => recover k h p i j (pos i j)

theorem closed (l : r^2-s^2=t)
    (pa : 0<tau P (t • F)) (pb : 0<tau Q ((-t) • F))
    (sa : Pᵀ=P) (sb : Qᵀ=Q) (sf : Fᵀ=F)
    (ua : ∀ i j,0≤resol P (t • F) i j) (ub : ∀ i j,0≤resol Q ((-t) • F) i j)
    (G : Sq X) :
    tau (coupled r s P Q) (block F G) = (tau P (t • F)*tau Q ((-t) • F))*
      tau (blend r s (read P (t • F)) (read Q ((-t) • F))) (F+G) := by
  have a := solve pa.ne'
  have b := solve pb.ne'
  have e (x : ℝ) : (x • F)ᵀ=x • F := by rw [Matrix.transpose_smul,sf]
  rw [read_eq a (symm_works a sa (e _)) pa ua,read_eq b (symm_works b sb (e _)) pb ub]
  exact physical_split l a b G

#print axioms one_closed
#print axioms two_closed
#print axioms closed
end Words158
