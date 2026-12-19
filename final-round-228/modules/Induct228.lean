import Newton228
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem commonNewton [Nonempty I] [Nonempty J] (r:I→ℂ) (z:J→ℂ)
    (P Q:Polynomial ℂ) (s:P=∏i,(X-C (r i))) (t:Q=∏i,(X-C (z i)))
    (n:ℕ) (u:∀i,r i≠0) (v:∀i,z i≠0) (e:(P*Q).coeff 0=1)
    (l:∀k<n,(derivative P*Q).coeff k/(Fintype.card I:ℂ)=
      (derivative Q*P).coeff k/(Fintype.card J:ℂ)) :
    ∀m≤n,negPower r m=negPower z m := by
  have b : ∀m,∀k,m+k<n → weighted r Q m k=weighted z P m k := by
    intro m
    induction m with
    | zero =>
      intro k hk
      rw [markBase r P Q s,markBase z Q P t]
      exact l k (by omega)
    | succ m ih =>
      intro k hk
      have eq : negPower r (m+1)=negPower z (m+1) := by
        rw [markValue r P Q s u m e,markValue z Q P t v m (by rwa [mul_comm]),
          ih 0 (by omega)]
      rw [markThread r P Q s u,markThread z Q P t v,eq,mul_comm P Q,ih (k+1) (by omega)]
  intro m hm
  cases m with
  | zero =>
    have hi : (Fintype.card I:ℂ)≠0 := by exact_mod_cast Fintype.card_pos.ne'
    have hj : (Fintype.card J:ℂ)≠0 := by exact_mod_cast Fintype.card_pos.ne'
    simp only [negPower,pow_zero,sum_const,card_univ,nsmul_eq_mul,mul_one,div_self hi,div_self hj]
  | succ m =>
    rw [markValue r P Q s u m e,markValue z Q P t v m (by rwa [mul_comm]),b m 0 (by omega)]

theorem torNewton (L M n:ℕ) [NeZero L] [NeZero M] (h:2*n<L) (g:2*n<M) (q:ℝ)
    (r:Tor L→ℂ) (z:Tor M→ℂ) (s:torPoly L q=∏i,(X-C (r i)))
    (t:torPoly M q=∏i,(X-C (z i))) (u:∀i,Complex.normSq (r i)=1)
    (v:∀i,Complex.normSq (z i)=1) : ∀m≤n,negPower r m=negPower z m := by
  apply commonNewton r z _ _ s t n
    (fun i=>Complex.normSq_pos.mp (by rw [u];exact zero_lt_one))
    (fun i=>Complex.normSq_pos.mp (by rw [v];exact zero_lt_one))
  · rw [coeff_zero_eq_eval_zero,eval_mul,←coeff_zero_eq_eval_zero,←coeff_zero_eq_eval_zero,
      unitCoeff,unitCoeff,one_mul]
  · intro k hk
    exact derCross L M k (by omega) (by omega) q

#print axioms commonNewton
#print axioms torNewton

end Audit228
end
