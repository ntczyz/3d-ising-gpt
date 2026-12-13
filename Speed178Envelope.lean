import Minimal148
/-! Extend Growth148 and Minimal148 to differential coefficients whose
Taylor coefficients are dominated by *each fixed backward shift* of
the fast moment sequence. Only a fixed extra number of truncated
coefficients is needed after taking the first nonzero gradient. -/
namespace Speed178
open PowerSeries MovingPole148 Growth148 Finset
open scoped BigOperators
noncomputable section
variable {a : ℕ → ℝ} {I : Type*}

def slower (a : ℕ → ℝ) (v : Series) := ∀ L : ℕ, ∃ C : ℝ, 0 < C ∧
  ∀ n : ℕ, |coeff ℝ n v| ≤ C * a (n-L)

def allowed (a : ℕ → ℝ) : Relation I → Prop
  | .con x => slower a x
  | .var _ => True
  | .add p q => allowed a p ∧ allowed a q
  | .mul p q => allowed a p ∧ allowed a q

theorem one_le (h : Moment a) (n : ℕ) : 1 ≤ a n := by
  simpa only [h.unit] using h.mono (Nat.zero_le n)

theorem bounded_slower (h : Moment a) (x : Series)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, |coeff ℝ n x| ≤ C) : slower a x := by
  obtain ⟨C,p,z⟩ := hb
  exact fun L => ⟨C,p,fun n => (z n).trans (le_mul_of_one_le_right p.le (one_le h _))⟩

variable {L : ℕ}
def narrow (L : ℕ) (a : ℕ → ℝ) (v : ℕ → Series) :=
  ∃ C : ℝ, ∃ D : ℕ, 0 < C ∧ ∀ N k : ℕ, k ≤ 2*N → k ≤ N+L →
    |coeff ℝ k (v N)| ≤ C*((N:ℝ)+1)^D*cap a N k

theorem narrow_sum (h : Moment a) {v w : ℕ → Series}
    (hv : narrow L a v) (hw : narrow L a w) :
    narrow L a (fun N => v N + w N) := by
  obtain ⟨C,D,hC,vc⟩ := hv
  obtain ⟨B,F,hB,wc⟩ := hw
  refine ⟨C+B,D+F,add_pos hC hB,?_⟩
  intro N k hk hL
  have ho : 1 ≤ (N:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg N)
  rw [map_add,add_mul,add_mul]
  refine (abs_add _ _).trans (add_le_add ((vc N k hk hL).trans ?_) ((wc N k hk hL).trans ?_))
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right ho (Nat.le_add_right D F)) hC.le) (cap_pos h _ _).le
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right ho (Nat.le_add_left F D)) hB.le) (cap_pos h _ _).le

theorem narrow_mul (h : Moment a) {v w : ℕ → Series}
    (hv : narrow L a v) (hw : narrow L a w) :
    narrow L a (fun N => v N * w N) := by
  obtain ⟨C,D,hC,vc⟩ := hv
  obtain ⟨B,F,hB,wc⟩ := hw
  refine ⟨2*C*B,D+F+1,by positivity,?_⟩
  intro N k hk hL
  let W := C*((N:ℝ)+1)^D*(B*((N:ℝ)+1)^F)*cap a N k
  have hp : 0 < W := mul_pos (by positivity) (cap_pos h N k)
  rw [coeff_mul]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ W ?_).trans ?_)
  · rintro ⟨x,y⟩ hm
    rw [mem_antidiagonal] at hm
    change x+y=k at hm
    rw [abs_mul]
    have wc' := wc N y (by omega) (by omega)
    refine (mul_le_mul (vc N x (by omega) (by omega)) wc' (abs_nonneg _) ((abs_nonneg _).trans (vc N x (by omega) (by omega)))).trans ?_
    rw [mul_mul_mul_comm]
    dsimp only [W]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← hm]
    exact cap_product h (by omega)
  · rw [Nat.card_antidiagonal,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    have aux : (k:ℝ)+1 ≤ 2*((N:ℝ)+1) := by
      have h' : (k:ℝ) ≤ 2*N := by exact_mod_cast hk
      linarith only [h']
    refine (mul_le_mul_of_nonneg_right aux hp.le).trans ?_
    dsimp only [W]
    rw [pow_succ,pow_add]
    exact le_of_eq (by ring)

theorem remainder_narrow (h : Moment a) {f : I → Series} (hf : jetBound a f)
    (p : Relation I) (hb : allowed a p) (L : ℕ) :
    narrow L a (fun N => ev (fun i => cut (f i) N) p) := by
  induction p with
  | con x =>
    obtain ⟨C,p,b⟩ := hb L
    refine ⟨C,0,p,?_⟩
    intro N k _ hk
    simp only [ev,pow_zero,mul_one]
    apply (b k).trans
    apply mul_le_mul_of_nonneg_left _ p.le
    exact (h.mono (show k-L ≤ min N k by omega)).trans
      (le_mul_of_one_le_right (h.pos _).le (one_le h _))
  | var i =>
    obtain ⟨C,D,hC,hf⟩ := hf i
    refine ⟨C,D,hC,?_⟩
    intro N k _ _
    simp only [ev,cut_coeff]
    split
    · rename_i hk
      rw [cap_le h hk]
      refine (hf k).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left (by positivity) ?_ D) hC.le) (h.pos _).le)
      exact add_le_add_right (Nat.cast_le.mpr hk) 1
    · rw [abs_zero]
      exact (mul_pos (by positivity) (cap_pos h N k)).le
  | add p q ih jh =>
    exact narrow_sum h (ih hb.1) (jh hb.2)
  | mul p q ih jh =>
    exact narrow_mul h (ih hb.1) (jh hb.2)

variable [Fintype I] [DecidableEq I]

/-- At the first nonzero gradient order, a polynomial lower bound on the
    linearized expression contradicts cubic growth of the log moments. -/
theorem obstruction_narrow (h : Moment a) {f : I → Series} (hf : jetBound a f)
    {c : ℝ} (hc : 0 < c) (M : ℕ)
    (fast : ∀ m ≥ M, c * (m:ℝ)^3 ≤ Real.log (a (2*m)))
    (p : Relation I) (hb : allowed a p) (d : ℕ)
    (lo : ∀ i, ∀ m < d, coeff ℝ m (grad f p i) = 0)
    {δ : ℝ} (hδ : 0 < δ) (L : ℕ)
    (hi : ∀ n ≥ L, δ*a n ≤ |∑ i, coeff ℝ d (grad f p i)*coeff ℝ n (f i)|) :
    ev f p ≠ 0 := by
  intro rel
  obtain ⟨C,D,hC,rest⟩ := remainder_narrow h hf p hb (d+1)
  apply too_fast a h.pos hc (div_pos (mul_pos hC (h.pos (d+1))) hδ)
    D M (d+1+L) fast
  intro N hN
  have key := first_pole_equation p f (fun i => tail (f i) (N+1)) (N+1) d
    (by omega) rel lo
  simp only [tail,coeff_mk,add_zero] at key
  have kp := congrArg abs (eq_neg_of_add_eq_zero_left key)
  rw [abs_neg] at kp
  have b := hi (N+1) (by omega)
  rw [← kp] at b
  have r := b.trans (rest N (d+(N+1)) (by omega) (by omega))
  rw [cap,min_eq_left (by omega),show d+(N+1)-N=d+1 by omega] at r
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff hδ]
  linarith only [r]

theorem euler_narrow (h : Moment a) (r : I → ℕ) (dist : Function.Injective r)
    {c : ℝ} (hc : 0 < c) (M : ℕ)
    (fast : ∀ m ≥ M, c * (m:ℝ)^3 ≤ Real.log (a (2*m)))
    (p : Relation I) (hb : allowed a p)
    (nz : ∃ i, grad (jets a r) p i ≠ 0) : ev (jets a r) p ≠ 0 := by
  classical
  have some_order : ∃ d, ∃ i, coeff ℝ d (grad (jets a r) p i) ≠ 0 := by
    by_contra! zero
    obtain ⟨i,hi⟩ := nz
    apply hi
    ext d
    rw [zero d i,map_zero]
  let d := Nat.find some_order
  have lo : ∀ i, ∀ m < d, coeff ℝ m (grad (jets a r) p i) = 0 := by
    intro i m hm
    by_contra nn
    exact Nat.find_min some_order hm ⟨i,nn⟩
  let g := fun i => coeff ℝ d (grad (jets a r) p i)
  obtain ⟨δ,dp,L,lower⟩ := polynomial_lower r dist g (Nat.find_spec some_order)
  have hf : jetBound a (jets a r) := by
    intro i
    refine ⟨1,r i,one_pos,?_⟩
    intro k
    rw [jets,coeff_mk,abs_of_nonneg
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg k) _) (h.pos k).le),one_mul]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left (Nat.cast_nonneg k) (le_add_of_nonneg_right one_pos.le) _) (h.pos k).le
  apply obstruction_narrow h hf hc M fast p hb d lo dp L
  intro n hn
  simp only [jets,coeff_mk,← mul_assoc,← sum_mul,abs_mul,abs_of_pos (h.pos n)]
  exact mul_le_mul_of_nonneg_right (lower n hn) (h.pos n).le

#print axioms euler_narrow
end
end Speed178
