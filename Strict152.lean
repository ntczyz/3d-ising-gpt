import Miss152
open Finset Mirror150 Tile148 Return150 Restart151 Real
open Pauli149 (Mat plus compatible T)
open scoped Matrix BigOperators
noncomputable section
namespace PrefixRoot152
variable {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
variable {A : Sq J} {v w : J → ℝ} {o : J} {d : ℝ}

theorem one_le (sy : Aᵀ=A) (nv : ∀ i,0≤v i) (nw : ∀ i,0≤w i)
    (vp : 0<v o) (wp : 0<w o) (ev : A *ᵥ v=v)
    (h : ∀ i, (A *ᵥ w) i ≤ d*w i) : 1 ≤ d := by
  have s : 0<Matrix.dotProduct v w := sum_pos'
    (fun i _ => mul_nonneg (nv i) (nw i)) ⟨o,mem_univ _,mul_pos vp wp⟩
  have bound : Matrix.dotProduct v (A *ᵥ w) ≤ d*Matrix.dotProduct v w := by
    rw [Matrix.dotProduct,Matrix.dotProduct,mul_sum]
    exact sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left (h i) (nv i)).trans_eq
      (mul_left_comm _ _ _)
  rw [Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,sy,ev] at bound
  exact le_of_mul_le_mul_right ((one_mul _).le.trans bound) s

variable {t q x y : ℝ} {E : Finset (I × I)} {r : ℕ}
theorem step_price (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (D : ℕ) (hd : ∀ i, degree E i ≤ D)
    (l : List I) (i : I) (fresh : i∉l)
    (early : Root (r+1) l (T t q E) x) (late : Root (r+1) (l++[i]) (T t q E) y) :
    1 ≤ (y/x)^((r+1)^(l.length+1))*(1-(Stable.chance (q^(D+2)))^(r+1)) := by
  have le := prefix_mono ht lt hq early late
  obtain ⟨xp,v,nv,vp,ev⟩ := early
  obtain ⟨yp,w,nw,wp,ew⟩ := late
  have sy := (still_valid _ _ _ ht lt hq yp E (l++[i]) (Nat.succ_pos r)).symm
  have nn : Positive (T t q E) := fun a b => (entry_pos _ _ ht lt hq E a b).le
  have sc := length_bound _ nn (l++[i]) (r+1) xp le
  rw [List.length_append,List.length_singleton] at sc
  apply one_le sy nw nv wp vp ew
  intro a
  have eq := local_loss ht lt hq hc D hd l i fresh xp v nv ev a
  let c := (y/x)^((r+1)^(l.length+1))
  have cp : 0≤c := pow_nonneg (div_nonneg yp.le xp.le) _
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left eq cp)
  simp only [Matrix.mulVec,Matrix.dotProduct,mul_sum]
  exact sum_le_sum fun b _ => (mul_le_mul_of_nonneg_right (sc a b) (nv b)).trans_eq
    (mul_assoc _ _ _)

def price (c : ℝ) (R : ℕ) := -log (1-(Stable.chance c)^R)
theorem retention {c : ℝ} (hc : 0<c) (r : ℕ) :
    0<1-(Stable.chance c)^(r+1) ∧ 1-(Stable.chance c)^(r+1)<1 := by
  have p : 0<Stable.chance c := by unfold Stable.chance; positivity
  have h : Stable.chance c<1 := by
    rw [Stable.chance,←one_div,div_lt_one (by positivity : 0<1+c^2)]
    exact lt_add_of_pos_right _ (by positivity)
  exact ⟨sub_pos.mpr (pow_lt_one p.le h (Nat.succ_ne_zero r)),sub_lt_self _ (pow_pos p _)⟩

theorem price_pos {c : ℝ} (hc : 0<c) (r : ℕ) : 0<price c (r+1) :=
  neg_pos.mpr (log_neg (retention hc r).1 (retention hc r).2)

theorem strict_price (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (D : ℕ) (hd : ∀ i, degree E i ≤ D)
    (l : List I) (i : I) (fresh : i∉l)
    (early : Root (r+1) l (T t q E) x) (late : Root (r+1) (l++[i]) (T t q E) y) :
    0 < price (q^(D+2)) (r+1) / ((r+1:ℝ)^(l.length+1)) ∧
    price (q^(D+2)) (r+1) / ((r+1:ℝ)^(l.length+1)) ≤ log y - log x := by
  have qp : 0<q := zero_lt_one.trans_le hq
  have cp : 0<q^(D+2) := pow_pos qp _
  have h := step_price ht lt hq hc D hd l i fresh early late
  have g := log_le_log zero_lt_one h
  rw [log_one,log_mul (pow_pos (div_pos late.1 early.1) _).ne' (retention cp r).1.ne',
    log_pow,log_div late.1.ne' early.1.ne',Nat.cast_pow,Nat.cast_add,Nat.cast_one] at g
  have rp : 0<(r+1:ℝ)^(l.length+1) := by positivity
  refine ⟨div_pos (price_pos cp r) rp,(div_le_iff rp).mpr ?_⟩
  unfold price
  linarith

#print axioms step_price
#print axioms price_pos
#print axioms strict_price
end PrefixRoot152
