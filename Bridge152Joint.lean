import Bridge152Shape
open scoped BigOperators
open Finset Tile148 Pauli149 Mirror150 Return150 Words151 Fold151Rank Restart151 Bridge151
noncomputable section
namespace Bridge152
variable {I : Type*} [Fintype I] [DecidableEq I]

def refresh (t q : ℝ) (ht : 0<t) (lt : t<1) (hq : 0<q)
    (E : Finset (I × I)) (C : Shape I) (p : Density I) : Density I :=
  fun m s => after (torus t q ht lt hq E m) (C m s) (p m s)

theorem prob_refresh (t q : ℝ) (ht : 0<t) (lt : t<1) (hq : 0<q)
    (E : Finset (I × I)) (C : Shape I) {p : Density I} {N : ℕ}
    (h : IsProbability N p) :
    IsProbability N (refresh t q ht lt hq E C p) := by
  refine ⟨fun m s => after_nn _ _ _ (h.1 m s),?_⟩
  simp only [refresh,after_mass,h.2]

theorem bill_read (M : Mat I) (z : ℝ) (R k : ℕ) (l u : List I) :
    average M z R l k (bill (hit u)) =
      ∑ m ∈ range (limit R k l), ∑ x, prob M z R k l m x * bill (hit u) (track x) := by
  classical
  have len (p : Path I) (hp : p ∈ pack plus (words R l) (k+1)) :
      1≤p.length ∧ p.length≤limit R k l := by
    obtain ⟨a,c⟩ := pack_bound R l _ _ hp
    exact ⟨by omega,c⟩
  unfold average
  conv_lhs =>
    lhs
    rw [total,by_length _ _ _ len]
  rw [sum_div]
  apply sum_congr rfl
  intro m _
  rw [←fixed_sum]
  simp only [kept,sum_filter,sum_div,prob]
  apply sum_congr rfl
  intro x _
  split <;> simp [div_mul_eq_mul_div]

theorem shape_tv {t q z : ℝ} (ht : 0<t) (lt : t<1) (hq : 1≤q)
    (E : Finset (I × I))
    (u w : List I) (nd : (u++w).Nodup) (all : ∀ i, i∈u++w)
    (R : ℕ) (root : IsRoot (T t q E) (u++w) R z)
    (k b : ℕ) (C : Shape I) (sub : ∀ m s, C m s ⊆ band b s w.toFinset) :
    let p := prior (T t q E) z R k (u++w)
    variation (limit R k (u++w)) p (refresh t q ht lt (zero_lt_one.trans_le hq) E C p)
      ≤ b * average (T t q E) z R (u++w) k (bill (hit u)) := by
  intro p
  have skip (i : I) (hi : i∈w.toFinset) : i ∉ u :=
    fun hu => List.disjoint_left.mp (List.nodup_append.mp nd).2.2 hu (List.mem_toFinset.mp hi)
  rw [bill_read,variation,div_le_iff (by norm_num : (0:ℝ)<2),mul_sum,sum_mul]
  apply sum_le_sum
  intro m _
  have e := sum_le_sum (s:=univ)
    (fun s _ => one_tv all skip ht lt hq E root k (sub m s))
  conv_rhs at e =>
    rw [←mul_sum,sum_comm]
  simp only [←mul_sum,count] at e
  refine e.trans_eq ?_
  simp only [mul_sum,sum_mul]
  apply sum_congr rfl
  intro x _
  ring

theorem joint_tv {t q z : ℝ} (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (E : Finset (I × I)) (D : ℕ) (hd : ∀ i, degree E i ≤ D)
    (u w : List I) (nd : (u++w).Nodup) (all : ∀ i, i∈u++w)
    (n : ℕ) (root : IsRoot (T t q E) (u++w) (n+2) z)
    (k b : ℕ) (C : Finset (Fin b × I)) (sub : ∀ i∈C, i.2∈w) :
    let B := budget (factor q D) (loss (q^(D+2)) (n+1))
    let N := limit (n+2) k (u++w)
    let p := prior (T t q E) z (n+2) k (u++w)
    let r := refresh t q ht lt (zero_lt_one.trans_le hq) E (offsets C) p
    IsProbability N p ∧ IsProbability N r ∧
      variation N p r ≤ b * B * (1-1/B)^u.length ∧
      (∑ y, |marginal N p (sample C) y - marginal N r (sample C) y|)/2
        ≤ b * B * (1-1/B)^u.length := by
  intro B N p r
  have nn : Positive (T t q E) := fun i j => (entry_pos t q ht lt hq E i j).le
  have mass := prob_prior nn root k
  have h := shape_tv ht lt hq E u w nd all (n+2) root k b (offsets C)
    (offsets_subset C (fun i hi => List.mem_toFinset.mpr (sub i hi)))
  have g : variation N p r ≤ b * B * (1-1/B)^u.length := by
    rw [mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left (tail_bound ht lt hq hc E D hd u w nd all n root k)
      (Nat.cast_nonneg b))
  exact ⟨mass,prob_refresh _ _ _ _ _ _ _ mass,g,(contraction _ _ _ (sample C)).trans g⟩

#print axioms bill_read
#print axioms shape_tv
#print axioms joint_tv
end Bridge152
