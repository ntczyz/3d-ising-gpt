import Bridge152TV
open scoped BigOperators
open Finset Tile148 Pauli149 Mirror150 Return150 Words151 Fold151Rank Restart151 Bridge151
noncomputable section
namespace Bridge152
variable {I Y : Type*} [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]

abbrev Reading (I Y : Type*) := ∀ m, Fin (m+1) → States m I → Y

def marginal (N : ℕ) (p : Density I) (a : Reading I Y) (y : Y) :=
  ∑ m ∈ range N, ∑ s, ∑ x, if a m s x=y then p m s x else 0

theorem marginal_prob {N : ℕ} {p : Density I} (h : IsProbability N p) (a : Reading I Y) :
    (∀ y, 0≤marginal N p a y) ∧ (∑ y, marginal N p a y)=1 := by
  constructor
  · intro y
    exact sum_nonneg (fun m _ => sum_nonneg (fun s _ => sum_nonneg
      (fun x _ => by split; exact h.1 m s x; exact le_rfl)))
  · unfold marginal
    rw [sum_comm]
    refine Eq.trans (sum_congr rfl ?_) h.2
    intro m _
    rw [sum_comm]
    apply sum_congr rfl
    intro s _
    rw [sum_comm]
    simp

theorem regroup_triangle {S : Type*} {D : Finset S} (a : S → Y → ℝ) :
    (∑ y, |∑ x ∈ D, a x y|) ≤ ∑ x ∈ D, ∑ y, |a x y| := by
  rw [sum_comm (s:=D)]
  exact sum_le_sum (fun i _ => abs_sum_le_sum_abs _ _)

theorem contraction (N : ℕ) (p r : Density I) (a : Reading I Y) :
    (∑ y, |marginal N p a y - marginal N r a y|)/2 ≤ variation N p r := by
  unfold marginal variation
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simp only [←sum_sub_distrib]
  refine (regroup_triangle (D:=range N) _).trans (sum_le_sum ?_)
  intro m _
  refine (regroup_triangle (D:=univ) _).trans (sum_le_sum ?_)
  intro s _
  refine (regroup_triangle (D:=univ) _).trans (sum_le_sum ?_)
  intro x _
  rw [sum_eq_single_of_mem (a m s x) (mem_univ _)]
  · simp
  intro y _ ne
  simp [Ne.symm ne]

-- Any finite pattern of offsets in the b-layer window, including a full block.
def sample {b : ℕ} (C : Finset (Fin b × I)) : Reading I (Config C) :=
  fun _ s x i => x (s+(i.val.1.val : Fin _),i.val.2)

theorem block_tv {t q z : ℝ} (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (E : Finset (I × I)) (D : ℕ) (hd : ∀ i, degree E i ≤ D)
    (u w : List I) (nd : (u++w).Nodup) (all : ∀ i, i∈u++w)
    (n : ℕ) (root : IsRoot (T t q E) (u++w) (n+2) z)
    (k b : ℕ) (A : Finset I) (sub : A ⊆ w.toFinset)
    (a : Reading I Y) :
    let B := budget (factor q D) (loss (q^(D+2)) (n+1))
    let N := limit (n+2) k (u++w)
    let p := prior (T t q E) z (n+2) k (u++w)
    let r := posterior t q ht lt (zero_lt_one.trans_le hq) E b A p
    (∑ y, |marginal N p a y - marginal N r a y|)/2 ≤ b * B * (1-1/B)^u.length :=
  (contraction _ _ _ a).trans (tv ht lt hq hc E D hd u w nd all n root k b A sub)

#print axioms marginal_prob
#print axioms contraction
#print axioms block_tv
end Bridge152
