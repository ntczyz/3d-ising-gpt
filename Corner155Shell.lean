import Corner155Fiber
import Flip155Duo
open Finset Mirror150 Bridge155 Flip155
open Words155 (SPD)
open scoped Matrix BigOperators
noncomputable section
namespace Corner155
variable {X Y : Type*} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y]
variable {D : X → ℝ} {V : Sq X} {n : ℕ}

structure Data (D : X → ℝ) (V : Sq X) : Prop where
  ok : Words155.Valid D V
  sym : ∀ i j,V i j=V j i
  gram : ∃ G : Sq X,(∀ i j,0<G i j) ∧ ∀ i j,V i j=∑ k,G i k*G j k
  beams : ∀ n,Full (beam V (n:=n))

def evenMat (h : Halo X Y (2*n)) : Sq (Line X n × Y) :=
  fun p q => h p.2 q.2 (duo p.1 q.1)

def oddMat (h : Halo X Y (2*n+1)) (c : X) : Sq (Line X n × Y) :=
  fun p q => h p.2 q.2 (zip p.1 c q.1)

theorem peel_even (d : Data D V) (h : Halo X Y (2*n+2))
    (p : SPD (evenMat (n:=n+1) h)) :
    SPD (evenMat (n:=n) (shell D V h)) := by
  let U := Line X n × (X × Y)
  let w : X × Y → Line X n → ℝ := fun a => strand D V a.1
  let f : U → X := fun a => lastOf a.2.1 a.1
  have pw : ∀ i a,0<w i a :=
    fun i a => prod_pos (fun k _ => mul_pos (d.ok.d _) (d.ok.v _ _))
  obtain ⟨G,g,e⟩ := d.gram
  have a := push (beam_inj d.sym (d.beams n)) pw
    (schur (reindex p (move X Y n)) f G g e)
  convert a using 1
  ext u v
  rw [evenMat,shell,glow_duo D V d.sym]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by
    simp only [move,Equiv.coe_fn_mk,f,w,beam,evenMat,mul_assoc]))

theorem peel_odd (d : Data D V) (h : Halo X Y (2*n+1+2))
    (p : ∀ c,SPD (oddMat (n:=n+1) h c)) (k : X) :
    SPD (oddMat (n:=n) (shell D V h) k) := by
  let w : X → X × Y → Line X n → ℝ := fun c i => strip D V i.1 c
  have pw (c : X) : ∀ i a,0<w c i a := by
    intro i a
    exact mul_pos (mul_pos (prod_pos (fun _ _ => d.ok.d _))
      (prod_pos (fun _ _ => d.ok.v _ _))) (d.ok.v _ _)
  have a := weighted (fun c => push (beam_inj d.sym (d.beams n)) (pw c)
    (reindex (p c) (move X Y n))) (fun c => mul_pos (d.ok.d c) (d.ok.v k c))
  convert a using 1
  ext u v
  rw [oddMat,shell,glow_zip D V d.sym,sum_comm,Matrix.sum_apply]
  apply sum_congr rfl
  intro c _
  simp only [Matrix.smul_apply,smul_eq_mul,mul_sum,w,move,beam,oddMat,Equiv.coe_fn_mk]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))

#print axioms peel_even
#print axioms peel_odd
end Corner155
