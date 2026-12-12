import Words154
open Finset Tile148 Pauli149 Words151 Mirror150
open Bridge153 (scalar scalar_words scalar_two)
open scoped BigOperators
noncomputable section
namespace Words154
variable {t v x : ℝ}

def beta (t : ℝ) := ((1-t)/2)^2

theorem unit_bounded (ht : 0<t) (lt : t<1) (m : ℕ) (nx : 0≤x) (lx : x≤1) :
    0≤scalar t 2 m x ∧ scalar t 2 m x≤1 := by
  induction m generalizing x with
  | zero => exact ⟨nx,lx⟩
  | succ m ih =>
    obtain ⟨a,b⟩ := ih nx lx
    obtain ⟨c,d⟩ := ih (mul_nonneg ht.le nx) ((mul_le_of_le_one_left nx lt.le).trans lx)
    rw [scalar_two]
    refine ⟨by positivity,?_⟩
    have aux (a b : ℝ) (ha : 0≤a) (la : a≤1) (hb : 0≤b) (lb : b≤1) :
        (a+b)/2+((a-b)/2)^2≤1 := by
      nlinarith only [ha,la,hb,lb,mul_nonneg (sub_nonneg.mpr la) (sub_nonneg.mpr lb),
        mul_nonneg (sub_nonneg.mpr la) ha,mul_nonneg (sub_nonneg.mpr lb) hb]
    exact aux _ _ a b c d

theorem scalar_nonneg (ht : 0<t) (lt : t<1) (m : ℕ) (nv : 0≤v) :
    0≤scalar t 2 m v := by
  have e := scalar_words 2 (List.finRange m) List.mem_finRange
    (List.nodup_finRange m) t 1 v
  rw [List.length_finRange] at e
  rw [e]
  apply sum_nonneg
  intro w _
  exact mul_nonneg (pow_nonneg nv _) (Words152.physical_pos
    (fun i j => (entry_pos t 1 ht lt le_rfl ∅ i j).le) _ _ _)

theorem attenuate (ht : 0<t) (lt : t<1) (m : ℕ) (nv : 0≤v) :
    scalar t 2 m (t*v) ≤ t * scalar t 2 m v := by
  have e (x : ℝ) := scalar_words 2 (List.finRange m) List.mem_finRange
    (List.nodup_finRange m) t 1 x
  simp only [List.length_finRange] at e
  rw [e,e,mul_sum]
  apply sum_le_sum
  intro w _
  have tp : t^travel w ≤ t := by
    rw [travel,pow_succ]
    exact mul_le_of_le_one_left ht.le (pow_le_one _ ht.le lt.le)
  rw [mul_pow,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right tp (pow_nonneg nv _))
    (Words152.physical_pos (fun i j => (entry_pos t 1 ht lt le_rfl ∅ i j).le) _ _ _)

theorem growth (ht : 0<t) (lt : t<1) (m : ℕ) (nv : 0≤v) :
    (beta t * v)^(2^m) ≤ beta t * scalar t 2 m v := by
  induction m with
  | zero => simp [scalar]
  | succ m ih =>
    have p := scalar_nonneg ht lt m nv
    have q := scalar_nonneg ht lt m (mul_nonneg ht.le nv)
    have r : 0≤beta t := sq_nonneg _
    have a := attenuate ht lt m nv
    have b := mul_nonneg (sub_nonneg.mpr lt.le) p
    have h : beta t*(scalar t 2 m v)^2 ≤ scalar t 2 (m+1) v := by
      rw [scalar_two,beta,←mul_pow]
      apply le_trans (pow_le_pow_left (by linarith : 0≤(1-t)/2*scalar t 2 m v)
        (by linarith only [a] : (1-t)/2*scalar t 2 m v ≤
          (scalar t 2 m v-scalar t 2 m (t*v))/2) 2)
      exact le_add_of_nonneg_left (by positivity)
    rw [pow_succ,pow_mul]
    apply le_trans (pow_le_pow_left (by positivity) ih 2)
    rw [mul_pow,sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left h r

theorem split_clock (ht : 0<t) (lt : t<1) (m d : ℕ) (lv : 1≤v)
    (nx : 0≤x) (lx : x≤1) :
    scalar t 2 m (v*x) ≤ v^d + x^d * scalar t 2 m v := by
  have nv := zero_le_one.trans lv
  have one := (unit_bounded ht lt m (x:=1) zero_le_one le_rfl).2
  have k : v^d * scalar t 2 m 1 ≤ v^d := mul_le_of_le_one_right (pow_nonneg nv d) one
  refine le_trans ?_ (add_le_add_right k _)
  have e (x : ℝ) := scalar_words 2 (List.finRange m) List.mem_finRange
    (List.nodup_finRange m) t 1 x
  simp only [List.length_finRange] at e
  rw [e,e,e,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro w _
  have p := Words152.physical_pos
    (fun i j : Config (Fin m) => (entry_pos t 1 ht lt le_rfl ∅ i j).le) plus plus w
  rw [one_pow,one_mul,←mul_assoc,←add_mul]
  apply mul_le_mul_of_nonneg_right _ p
  rw [mul_pow,mul_comm (x^d)]
  rcases le_total (travel w) d with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one _ nx lx)).trans
      (pow_le_pow_right lv h)
  · apply le_add_of_nonneg_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one nx lx h) (by positivity)


theorem separated (ht : 0<t) (lt : t<1) (m : ℕ) (lv : 1≤v)
    (big : 2≤(beta t)^2*v) (nx : 0≤x) (lx : x≤1) :
    scalar t 2 (m+1) (v*x) / scalar t 2 (m+1) v ≤
      x^(2^m) + beta t / 2^(2^m) := by
  have nv := zero_lt_one.trans_le lv
  have bp : 0<beta t := pow_pos (div_pos (sub_pos.mpr lt) (by norm_num)) _
  have k := growth ht lt (m+1) nv.le
  have vp := pos_of_mul_pos_right ((pow_pos (mul_pos bp nv) _).trans_le k) bp.le
  rw [pow_succ',pow_mul,mul_pow,sq v] at k
  have z : (2:ℝ)^(2^m)*v^(2^m)≤beta t*scalar t 2 (m+1) v := by
    apply le_trans _ k
    rw [←mul_pow,←mul_assoc]
    exact pow_le_pow_left (by positivity) (by linarith only [mul_le_mul_of_nonneg_right big nv.le]) _
  rw [div_le_iff vp,add_mul,div_mul_eq_mul_div]
  apply (split_clock ht lt (m+1) (2^m) lv nx lx).trans
  rw [add_comm]
  exact add_le_add_left ((le_div_iff (by positivity : (0:ℝ)<2^(2^m))).mpr
    (by rw [mul_comm]; exact z)) _

#print axioms separated
#print axioms unit_bounded
#print axioms attenuate
#print axioms growth
#print axioms split_clock
end Words154

