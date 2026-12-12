import Bridge155Core
open scoped Matrix BigOperators
open Finset Mirror150
noncomputable section
namespace Bridge155
variable {X : Type*} [Fintype X] [DecidableEq X] {V : Sq X} {n : ℕ}

theorem beam_cons (V : Sq X) (a b : X) (x y : Line X n) :
    beam V (Fin.cons a x) (Fin.cons b y) = V a b * beam V x y := by
  rw [beam,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,beam]

theorem beam_full (vf : Full V) (n : ℕ) : Full (beam (n:=n) V) := by
  induction n with
  | zero =>
    intro c h x
    have e := h x
    rw [sum_eq_single_of_mem x (mem_univ _) (fun y _ ne =>
      False.elim (ne (Subsingleton.elim y x)))] at e
    simpa [beam] using e
  | succ n ih =>
    intro c h x
    let d := fun b : X => fun y : Line X n => c (Fin.cons b y)
    have k (a : X) (u : Line X n) :
        ∑ b,V a b * ∑ y,beam V u y * d b y = 0 := by
      have e := h (Fin.cons a u)
      rw [line_sum] at e
      simpa only [d,beam_cons,mul_assoc,←mul_sum] using e
    have e (b : X) (u : Line X n) : ∑ y,beam V u y*d b y=0 :=
      vf (fun z => ∑ y,beam V u y * d z y) (fun a => k a u) b
    have g := ih (d (x 0)) (e (x 0)) (Fin.tail x)
    simpa [d] using g

#print axioms beam_full
end Bridge155
