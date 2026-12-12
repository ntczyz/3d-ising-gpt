import Words158
open Matrix Mirror150
open scoped Matrix BigOperators
noncomputable section
namespace Words158
variable {X : Type*} [Fintype X] [DecidableEq X]

def coupled (r s : ℝ) (P Q : Sq X) := mix r s * block P Q * mix r s
def blend (r s : ℝ) (P Q : Sq X) := s^2 • P + r^2 • Q

theorem expand (r s : ℝ) (P Q : Sq X) :
    coupled r s P Q=fromBlocks (r^2 • P+s^2 • Q)
      ((r*s) • P+(r*s) • Q) ((r*s) • P+(r*s) • Q) (blend r s P Q) := by
  simp only [coupled,blend,mix,block,fromBlocks_multiply,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_one,Matrix.one_mul,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,
    smul_smul,sq,mul_comm s r]

theorem only_bottom (r s : ℝ) (P Q F : Sq X) :
    tau (coupled r s P Q) (block 0 F)=tau (blend r s P Q) F := by
  rw [expand,tau,block,fromBlocks_multiply]
  simp only [Matrix.zero_mul,add_zero,zero_add]
  have e (A B : Sq X) :
      1-fromBlocks (0 : Sq X) 0 A B=fromBlocks (1 : Sq X) 0 (-A) (1-B) := by
    ext (i|i) (j|j) <;> simp [Matrix.one_apply]
  rw [e,det_fromBlocks_zero₁₂,det_one,one_mul]
  rfl

theorem signed_split {r s t : ℝ} (l : r^2-s^2=t) (P Q F : Sq X) :
    tau (coupled r s P Q) (block F (-F))=tau P (t • F)*tau Q ((-t) • F) := by
  rw [coupled,dressed_tau,sign_cancel,l,show s^2-r^2 = -t by linarith,block_tau]

theorem physical_split {r s t : ℝ} (l : r^2-s^2=t)
    {P Q F A B : Sq X} (a : Works P (t • F) A) (b : Works Q ((-t) • F) B)
    (G : Sq X) :
    tau (coupled r s P Q) (block F G) =
      (tau P (t • F)*tau Q ((-t) • F))*tau (blend r s A B) (F+G) := by
  have f : Works (coupled r s P Q) (block F (-F)) (coupled r s A B) := by
    apply dressed_works
    rw [sign_cancel,l,show s^2-r^2 = -t by linarith]
    exact block_works a b
  have h : block F G=block F (-F)+block 0 (F+G) := by
    rw [block,block,block,fromBlocks_add]
    simp
  rw [h,update f,signed_split l,only_bottom]

theorem half_order (t : ℝ) (P Q F G : Sq X)
    (p : tau P (t • F)≠0) (q : tau Q ((-t) • F)≠0) :
    tau (coupled ((1+t)/2) ((1-t)/2) P Q) (block F G) =
    (tau P (t • F)*tau Q ((-t) • F))*
      tau (blend ((1+t)/2) ((1-t)/2) (resol P (t • F)) (resol Q ((-t) • F))) (F+G) :=
  physical_split (by ring) (solve p) (solve q) G

#print axioms signed_split
#print axioms physical_split
#print axioms half_order
end Words158
