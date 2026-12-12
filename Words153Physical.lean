import Words153Trace
import ReturnRoot150

/-! The trace certificate for the real Ising matrix and all bounded path insertions. -/
open Mirror150 Finset Tile148 Pauli149 OrbitInsert149 Return150 IsingPair150
open scoped Matrix BigOperators
noncomputable section
namespace Words153
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {t q z α : ℝ} {E : Finset (I × I)} {h : Config I → ℝ}

theorem vertical (x : ℝ) : V (I:=I) x * V x = V (x^2) := by
  ext a b
  simp only [Matrix.mul_apply,V,Matrix.of_apply,← Finset.prod_mul_distrib]
  have k := Finset.prod_univ_sum (fun _ : I => (Finset.univ : Finset Bool))
    (fun i y => edge x (a i) y * edge x y (b i))
  rw [Fintype.piFinset_univ] at k
  rw [←k]
  apply prod_congr rfl
  intro i _
  cases a i <;> cases b i <;> norm_num [Fintype.sum_bool,edge,spin] <;> ring

theorem base_gram (ht : 0≤t) (q : ℝ) (E : Finset (I × I)) :
    ∃ Y : Mat I,T t q E = Yᵀ*Y := by
  refine ⟨V (Real.sqrt t) * Matrix.diagonal (half q E),?_⟩
  rw [Matrix.transpose_mul,Matrix.diagonal_transpose,V_symm,mul_assoc,←mul_assoc (V _),
    vertical,Real.sq_sqrt ht,T,mul_assoc]

theorem power_gram (ht : 0≤t) (q : ℝ) (E : Finset (I × I)) (n : ℕ) :
    ∃ Y : Mat I,(T t q E)^n = Yᵀ*Y := by
  induction n using Nat.twoStepInduction with
  | H1 => exact ⟨1, by simp⟩
  | H2 => simpa using base_gram ht q E
  | H3 n ih _ =>
    obtain ⟨Y,e⟩ := ih
    refine ⟨Y * T t q E,?_⟩
    rw [pow_succ,pow_succ',e,Matrix.transpose_mul,T_symmetric]
    simp only [mul_assoc]

theorem powers (eig : PositivePair t q E α h) (n : ℕ) :
    (T t q E)^n *ᵥ h = α^n • h := by
  have e : T t q E *ᵥ h = α • h := funext eig.eigen
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',←Matrix.mulVec_mulVec,ih,Matrix.mulVec_smul,e,smul_smul,pow_succ]

theorem G_pos {U : Sq I} (up : ∀ i j,0<U i j) (m : ℕ) :
    ∀ i j,0<G^[m] U i j := by
  induction m with
  | zero => exact up
  | succ m ih =>
    intro i j
    rw [Function.iterate_succ_apply',G,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,
      smul_eq_mul,smul_eq_mul]
    have nn : Positive (G^[m] U) := fun a b => (ih a b).le
    exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (ih i j))
      (mul_nonneg (by norm_num) (positive_mul nn nn i j))

theorem G_sym {U : Sq I} (us : Uᵀ=U) (m : ℕ) : (G^[m] U)ᵀ=G^[m] U := by
  induction m with
  | zero => exact us
  | succ m ih =>
    rw [Function.iterate_succ_apply',G,Matrix.transpose_add,Matrix.transpose_smul,
      Matrix.transpose_smul,Matrix.transpose_mul,ih]

theorem root_lower {U : Mat I} {u : ℝ} {l : List I}
    (hp : ∀ i,0<h i) (up : 0<u) (nn : ∀ i j, 0<U i j)
    (hu : U *ᵥ h = u • h) (all : ∀ i, i∈l) (done : 1≤process 2 U l plus plus) :
    1≤u := by
  have np := inv_pos.mpr up
  have big : Major (u⁻¹ • U) h := by
    intro i
    rw [mul_smul,hu,smul_smul,inv_mul_cancel up.ne',one_smul]
  have x := pass_major 2 (K:=u⁻¹ • U) (fun i j => (mul_pos np (nn i j)).le)
    (fun i => (hp i).le) big l plus
  rw [scalar_read 2 _ l all h] at x
  by_contra! bad
  have b : 1<u⁻¹ := by rw [←one_div,lt_div_iff up,one_mul]; exact bad
  have k := strict_test U nn 1 l zero_le_one b
  rw [test,test,one_smul] at k
  exact (lt_mul_of_one_lt_left (hp plus) (done.trans_lt k)).not_le x

theorem physical (ht : 0<t) (lt : t<1) (hq : 0<q) (eig : PositivePair t q E α h)
    (zp : 0<z) (m n : ℕ) {M : Mat I} (hm : ∀ i j,|M i j|≤((T t q E)^n) i j) :
    let U := G^[m] (z • T t q E)
    let P := U*U
    let S := Matrix.trace P
    let F := Matrix.trace (P*P)
    let B := Matrix.trace ((T t q E)^n * P)
    let u := g^[m] (z*α)
    u^2 ≤ S ∧ u^4 ≤ F ∧ F≤u^2*S ∧ 0<B ∧ 0<F ∧
    |Matrix.trace (M*P)/B-Matrix.trace (M*proj h)/α^n| ≤ 2*(S^2-F)/F := by
  have np : ∀ i j,0<(z • T t q E) i j :=
    fun i j => mul_pos zp (T_positive _ _ ht lt hq E i j)
  have us := G_sym (U:=z • T t q E) (by rw [Matrix.transpose_smul,T_symmetric]) m
  have ev : T t q E *ᵥ h = α • h := funext eig.eigen
  have hu := eigen ev m z
  have un : Positive (G^[m] (z • T t q E)) := fun i j => (G_pos np m i j).le
  have up := (bound_aux (x:=0) (mul_pos zp eig.root) le_rfl zero_lt_one m).1
  have hs : ((T t q E)^n)ᵀ=(T t q E)^n := by rw [Matrix.transpose_pow,T_symmetric]
  obtain ⟨a,b,c⟩ := trace_pressure us hu eig.unit eig.positive un
  exact ⟨a,b,c,trace_ratio hs (powers eig n) eig.positive hm (pow_pos eig.root n)
    (power_gram ht.le q E n) us hu eig.unit up un⟩

#print axioms vertical
#print axioms power_gram
#print axioms root_lower
#print axioms physical
end Words153

