import TailRec105
namespace HankelTail105
open BigOperators
noncomputable section

def eval (f : ℕ → ℝ) {r : ℕ} (k : Fin r → ℕ) (a : Fin r → ℝ) (n : ℕ) :=
  ∑ i,a i*f (k i+n)
def form (f : ℕ → ℝ) {r : ℕ} (k : Fin r → ℕ) (a : Fin r → ℝ) :=
  ∑ i,a i*eval f k a (k i)
def PSD (f : ℕ → ℝ) := ∀ (r : ℕ) (k : Fin r → ℕ) (a : Fin r → ℝ),0≤form f k a

theorem expand (f : ℕ → ℝ) {r : ℕ} (k : Fin r → ℕ) (a : Fin r → ℝ) (j : ℕ) (t : ℝ) :
    form f (Fin.cases j k) (Fin.cases t a) =
      t^2*f (j+j)+2*t*eval f k a j+form f k a := by
  have ev (n : ℕ) : eval f (Fin.cases j k) (Fin.cases t a) n=t*f (j+n)+eval f k a n := by
    simp only [eval,Fin.sum_univ_succ,Fin.cases_zero,Fin.cases_succ]
  unfold form
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero,Fin.cases_succ,ev,mul_add,Finset.sum_add_distrib]
  have e : (∑ i,a i*(t*f (j+k i)))=t*eval f k a j := by
    rw [eval,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.add_comm j]; ring
  rw [e]; ring

theorem null (f : ℕ → ℝ) (pos : PSD f) {r : ℕ} (k : Fin r → ℕ) (a : Fin r → ℝ)
    (zero : form f k a=0) (j : ℕ) : eval f k a j=0 := by
  let b := eval f k a j
  let c := f (j+j)
  have h (t : ℝ) : 0≤t^2*c+2*t*b := by
    simpa only [expand,zero,add_zero] using pos (r+1) (Fin.cases j k) (Fin.cases t a)
  have absolute : 0<(abs c)+1 := by positivity
  have u := h (-b/((abs c)+1))
  have v : 0 ≤ b^2*c-2*b^2*(abs c+1) := by
    apply (mul_nonneg u (sq_nonneg (abs c+1))).trans_eq
    field_simp [absolute.ne']; ring
  by_contra ne
  have bp : 0<b^2 := sq_pos_of_ne_zero ne
  have bc := mul_le_mul_of_nonneg_left (le_abs_self c) bp.le
  have extra := mul_nonneg bp.le (abs_nonneg c)
  nlinarith

theorem retreat (f : ℕ → ℝ) (pos : PSD f) {r : ℕ} (k : Fin r → ℕ) (a : Fin r → ℝ) (B : ℕ)
    (tail : ∀ n,B≤n → eval f k a n=0) : ∀ n,1≤n → eval f k a n=0 := by
  induction B with
  | zero => exact fun n _ => tail n (Nat.zero_le n)
  | succ B ih =>
    by_cases z : B=0
    · subst B; exact tail
    apply ih
    intro n hn
    by_cases h : B+1≤n
    · exact tail n h
    have e : n=B := by omega
    subst n
    let k' := fun i => k i+B
    have shift (v : ℕ) : eval f k' a v = eval f k a (B+v) := by simp [eval,k',Nat.add_assoc]
    have vanish : form f k' a=0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [shift,tail _ (by dsimp [k']; omega),mul_zero]
    simpa [shift] using null f pos k' a vanish 0

theorem recurrence (f : ℕ → ℝ) (pos : PSD f) {r B : ℕ} (c : Fin r → ℝ)
    (tail : ∀ n,B≤n → f (n+r)=∑ i,c i*f (n+i.val)) :
    ∀ n,1≤n → f (n+r)=∑ i,c i*f (n+i.val) := by
  let k : Fin (r+1) → ℕ := Fin.cases r (fun i => i.val)
  let a : Fin (r+1) → ℝ := Fin.cases 1 (fun i => -c i)
  have residual (n : ℕ) : eval f k a n=f (n+r)-∑ i,c i*f (n+i.val) := by
    simp [eval,k,a,Fin.sum_univ_succ,Finset.sum_neg_distrib,Nat.add_comm,sub_eq_add_neg]
  have th := retreat f pos k a B (fun n h => by rw [residual,tail n h,sub_self])
  intro n hn
  exact sub_eq_zero.mp ((residual n).symm.trans (th n hn))

theorem physical_if_psd (r : ℕ) : ∃ ε : ℝ,0<ε ∧ ∀ K,0<K → K<ε → PSD (FreeState105.correlation K) →
    ¬ ∃ (B : ℕ) (c : Fin (r+1) → ℝ),∀ n,B≤n → FreeState105.correlation K (n+(r+1))=
      ∑ i,c i*FreeState105.correlation K (n+i.val) := by
  obtain ⟨ε,hε,obs⟩ := TailRec105.after_fixed 1 r
  refine ⟨ε,hε,fun K hk he pos h => ?_⟩
  obtain ⟨B,c,tail⟩ := h
  exact obs K hk he ⟨c,recurrence _ pos c tail⟩

end
end HankelTail105



