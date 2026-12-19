import Cubic228
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

variable (L:ℕ) [NeZero L]
theorem translateEdges (S:Finset (Tor L)) (z:Tor L) :
    edges L ((Equiv.addRight z).finsetCongr S)=edges L S := by
  rw [edgesSum,edgesSum,←Equiv.sum_comp (Equiv.addRight z) (fun v=>∑d,
    edgeCost ((Equiv.addRight z).finsetCongr S) v (v+dir L d))]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro d _
  have h : (Equiv.addRight z) v+dir L d=(Equiv.addRight z) (v+dir L d) :=
    add_right_comm v z _
  simp only [h,edgeCost,Equiv.finsetCongr_apply,mem_map_equiv,Equiv.symm_apply_apply]

theorem pinFlat (q:ℝ) (v w:Tor L) : torPin L q v=torPin L q w := by
  let z := w-v
  have h : (Equiv.addRight z) v=w := by change v+(w-v)=w; rw [add_comm,sub_add_cancel]
  rw [torPin,torPin,←Equiv.sum_comp (Equiv.addRight z).finsetCongr
    (fun S=>if w∈S then torTerm L q S else 0)]
  apply sum_congr rfl
  intro S _
  have g : w∈(Equiv.addRight z).finsetCongr S ↔ v∈S := by
    rw [Equiv.finsetCongr_apply,mem_map_equiv,←h,Equiv.symm_apply_apply]
  have b : ((Equiv.addRight z).finsetCongr S).card=S.card := by rw [Equiv.finsetCongr_apply,card_map]
  simp only [g,torTerm,translateEdges,b]

theorem markMono (z:ℂ) (n:ℕ) : X*derivative (C z*X^n)=C (n:ℂ)*(C z*X^n) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_mul,derivative_C,zero_mul,zero_add,derivative_X_pow,Nat.add_sub_cancel]
    rw [pow_succ]
    ring

theorem pinDeriv (q:ℝ) (v:Tor L) :
    C (Fintype.card (Tor L):ℂ)*torPin L q v=X*derivative (torPoly L q) := by
  have g : C (Fintype.card (Tor L):ℂ)*torPin L q v=∑ w,torPin L q w := by
    calc
      _ = ∑ _w:Tor L,torPin L q v := by
        rw [sum_const,card_univ,nsmul_eq_mul,map_natCast]
      _ = _ := sum_congr rfl (fun w _=>pinFlat L q v w)
  rw [g]
  have e : torPoly L q = ∑S:Finset (Tor L),torTerm L q S := rfl
  simp only [torPin,e,derivative_sum,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,torTerm,markMono,map_natCast]

theorem pinCross (M n:ℕ) [NeZero M] (h:2*n<L) (g:2*n<M) (q:ℝ) :
    (torPin L q 0*torPoly M q).coeff n=(torPoly L q*torPin M q 0).coeff n := by
  have e := occupiedCross (depth n) (center n) q n (cube L) (cube M) (jump L) (jump M)
    (depthCenter n) (fun x k=>depthCube L n h x k.le) (fun x k=>depthCube M n g x k.le)
    (periodicAligned n L M h g) (periodicAligned n M L g h)
  obtain ⟨v,_,a⟩ := mem_image.mp (depthCube L n h _ (le_of_eq (depthCenter n) |>.trans (Nat.zero_le _)))
  obtain ⟨w,_,b⟩ := mem_image.mp (depthCube M n g _ (le_of_eq (depthCenter n) |>.trans (Nat.zero_le _)))
  rw [torBulk,torBulk,←a,torPinned,a,←b,torPinned,pinFlat L q v 0,pinFlat M q w 0] at e
  exact e

#print axioms translateEdges
#print axioms pinFlat
#print axioms pinDeriv
#print axioms pinCross

end Audit228
end
