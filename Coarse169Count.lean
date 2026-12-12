import Coarse169Torus
open Gate165 Grid165 Finset Real Classical
open scoped BigOperators
noncomputable section
namespace Coarse169
variable {C V : Type} [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V]

theorem count (a b : V → C) :
    ((neutral a b).card:ℝ)*2^Fintype.card V =
       ((classes a b).card:ℝ) * (2:ℝ)^(2*Fintype.card C) := by
  have e := regroup a b (fun _ => 1)
  simpa only [sum_const,nsmul_eq_mul,mul_one,card_univ,State,Gauge,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,
    two_mul,pow_add] using e

theorem count_box (m n p : ℕ) :
    (classes A (B (torus m n p))).card=2^(6*((m+1)*(n+1)*(p+1))+1) := by
  have e := count A (B (torus m n p))
  rw [size_two,Nat.cast_ofNat] at e
  let g := (m+1)*(n+1)*(p+1)
  have w : Fintype.card (Cells m n p)=g := by
    simp [Cells,Cell,g,Fintype.card_prod,mul_assoc]
  have v : Fintype.card (Site (Fin (m+1)) (Fin (n+1)) (Fin (p+1)))=8*g := by
    simp only [Site,Cell,Corner,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,g]
    ring
  have r : ((classes A (B (torus m n p))).card:ℝ)=(2:ℝ)^(6*g+1) := by
    rw [v,w] at e
    apply mul_right_cancel₀ (show (2:ℝ)^(2*g)≠0 by positivity)
    rw [←e,←pow_add,show 6*g+1+2*g=8*g+1 by omega,pow_succ,mul_comm]
  exact_mod_cast r

#print axioms count
#print axioms count_box
end Coarse169
