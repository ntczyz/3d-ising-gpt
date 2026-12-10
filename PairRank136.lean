import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace PairRank136
open scoped BigOperators

abbrev Site (L : ℕ) := Fin L × Fin L
def gap (u v : ℕ) := (u-v)+(v-u)
def dist {L : ℕ} (u v : Site L) :=
  gap u.1.val v.1.val + gap u.2.val v.2.val

theorem triangle {L : ℕ} (x y z : Site L) : dist x z ≤ dist x y + dist y z := by
  unfold dist gap
  omega

theorem dist_symm {L : ℕ} (x y : Site L) : dist x y=dist y x := by
  unfold dist gap
  omega

theorem towards {L n : ℕ} (x y : Site L) (h : dist x y=n+1) :
    ∃ z : Site L, dist x z=1 ∧ dist z y=n := by
  have ha := x.1.isLt
  have hb := y.1.isLt
  have hc := x.2.isLt
  have hd := y.2.isLt
  unfold dist gap at h ⊢
  rcases lt_trichotomy x.1.val y.1.val with h1|h1|h1
  · refine ⟨(⟨x.1.val+1,by omega⟩,x.2),?_,?_⟩ <;> dsimp <;> omega
  · by_cases h2 : x.2.val<y.2.val
    · refine ⟨(x.1,⟨x.2.val+1,by omega⟩),?_,?_⟩ <;> dsimp <;> omega
    · refine ⟨(x.1,⟨x.2.val-1,by omega⟩),?_,?_⟩ <;> dsimp <;> omega
  · refine ⟨(⟨x.1.val-1,by omega⟩,x.2),?_,?_⟩ <;> dsimp <;> omega

theorem realize (L r : ℕ) (hl : 0<L) (hr : r≤2*(L-1)) :
    ∃ x y : Site L, dist x y=r := by
  let a := min r (L-1)
  have hh : a<L := by dsimp [a]; omega
  have hv : r-a<L := by dsimp [a]; omega
  refine ⟨(⟨0,hl⟩,⟨0,hl⟩),(⟨a,hh⟩,⟨r-a,hv⟩),?_⟩
  dsimp [dist,gap,a]
  omega

def G (L : ℕ) : Matrix (Site L) (Site L) ℕ := fun x y => if dist x y=1 then 1 else 0

theorem graph_swap {L : ℕ} (x y : Site L) : G L x y=G L y x := by simp [G,dist_symm x y]

/-- Work on ordered endpoints. On a symmetric pair observable each allowed
    unordered-pair neighbor occurs once, since it shares just one endpoint. -/
def layer (L : ℕ) : ℕ → Site L → Site L → ℕ
  | 0 => G L
  | n+1 => fun x y =>
    (∑ z, if z=y then 0 else G L x z * layer L n z y) +
    (∑ z, if z=x then 0 else layer L n x z * G L z y)

theorem layer_swap {L : ℕ} (n : ℕ) (x y : Site L) : layer L n x y=layer L n y x := by
  induction n generalizing x y with
  | zero => exact graph_swap x y
  | succ n ih =>
    simp only [layer]
    apply Eq.trans _ (add_comm _ _)
    apply congrArg₂ (·+·)
    · apply Finset.sum_congr rfl
      intro z _
      rw [graph_swap x z,ih z y,mul_comm]
    · apply Finset.sum_congr rfl
      intro z _
      rw [graph_swap z y,ih x z,mul_comm]

theorem walk_zero {L : ℕ} (n : ℕ) (x y : Site L) (h : n<dist x y) :
    (G L^n) x y=0 := by
  induction n generalizing x y with
  | zero =>
    have hn : x≠y := by intro e; subst y; simp [dist,gap] at h
    simp [Matrix.one_apply,hn]
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hz : dist x z=1
    · have hz' := triangle x z y
      rw [ih z y (by omega),mul_zero]
    · simp [G,hz]

theorem walk_pos {L : ℕ} (n : ℕ) (x y : Site L) (h : dist x y=n) :
    0<(G L^n) x y := by
  induction n generalizing x y with
  | zero =>
    have h1 : x.1.val=y.1.val := by unfold dist gap at h; omega
    have h2 : x.2.val=y.2.val := by unfold dist gap at h; omega
    have e : x=y := Prod.ext (Fin.ext h1) (Fin.ext h2)
    subst y
    simp [Matrix.one_apply]
  | succ n ih =>
    obtain ⟨z,ha,hb⟩ := towards x y h
    rw [pow_succ',Matrix.mul_apply]
    apply lt_of_lt_of_le (b:=G L x z*(G L^n) z y)
    · simpa [G,ha] using ih z y hb
    · exact Finset.single_le_sum (fun u _ => Nat.zero_le (G L x u * (G L^n) u y)) (Finset.mem_univ z)

/-- On and outside the first-arrival shell, the two-ended walk is precisely
    2^n times the number of one-ended length n+1 walks in the actual box. -/
theorem front {L : ℕ} (n : ℕ) (x y : Site L) (h : n+1≤dist x y) :
    layer L n x y=2^n*(G L^(n+1)) x y := by
  induction n generalizing x y with
  | zero => simp [layer]
  | succ n ih =>
    have hxy : dist x y≠1 := by omega
    have left : (∑ z, if z=y then 0 else G L x z*layer L n z y) =
        2^n*(G L^(n+1+1)) x y := by
      rw [pow_succ' (G L) (n+1),Matrix.mul_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      by_cases e : z=y
      · subst z; simp [G,hxy]
      · simp only [if_neg e]
        by_cases edge : dist x z=1
        · have ht := triangle x z y
          rw [ih z y (by omega)]
          ring
        · simp [G,edge]
    have right : (∑ z, if z=x then 0 else layer L n x z*G L z y) =
        2^n*(G L^(n+1+1)) x y := by
      rw [pow_succ (G L) (n+1),Matrix.mul_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      by_cases e : z=x
      · subst z; simp [G,hxy]
      · simp only [if_neg e]
        by_cases edge : dist z y=1
        · have ht := triangle x z y
          rw [ih x z (by omega)]
          ring
        · simp [G,edge]
    simp only [layer]
    rw [left,right,pow_succ (2:ℕ)]
    ring

theorem outside {L : ℕ} (n : ℕ) (x y : Site L) (h : n+1<dist x y) :
    layer L n x y=0 := by rw [front n x y (by omega),walk_zero (n+1) x y h,mul_zero]

theorem boundary_pos {L : ℕ} (n : ℕ) (x y : Site L) (h : dist x y=n+1) :
    0<layer L n x y := by
  rw [front n x y (by omega)]
  exact Nat.mul_pos (by positivity) (walk_pos _ _ _ h)

/-- Linear independence in finite-relation form. Only distinct endpoints are
    tested, so the same certificate applies on unordered noncoincident pairs. -/
theorem independent {L : ℕ} (hl : 0<L) (N : ℕ) (bound : N≤2*(L-1))
    (a : ℕ → ℚ) (zero : ∀ x y : Site L, x≠y →
      ∑ j ∈ Finset.range N, a j * (layer L j x y : ℚ) = 0) :
    ∀ j<N, a j=0 := by
  induction N with
  | zero => omega
  | succ n ih =>
    obtain ⟨x,y,hxy⟩ := realize L (n+1) hl bound
    have ne : x≠y := by intro e; subst y; simp [dist,gap] at hxy
    have hlast := zero x y ne
    rw [Finset.sum_range_succ] at hlast
    have van : ∑ j ∈ Finset.range n, a j*(layer L j x y : ℚ)=0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have h := Finset.mem_range.mp hj
      simp [outside j x y (by omega)]
    rw [van,zero_add] at hlast
    have nonzero : (layer L n x y : ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt (boundary_pos n x y hxy))
    have last := (mul_eq_zero.mp hlast).resolve_right nonzero
    have smaller : ∀ u v : Site L, u≠v → ∑ j ∈ Finset.range n, a j*(layer L j u v : ℚ)=0 := by
      intro u v huv
      simpa [Finset.sum_range_succ,last] using zero u v huv
    intro j hj
    by_cases e : j=n
    · simpa [e] using last
    · exact ih (by omega) smaller j (by omega)

#print axioms front
#print axioms independent
#print axioms layer_swap

open Matrix
/-- Exact regularization of a physical column when Γ=I+tB and c=tu.
    This applies over the rational functions in t without division here. -/
theorem regular_column {P R : Type*} [Fintype P] [DecidableEq P] [CommRing R]
    (t : R) (B : Matrix P P R) (u : P → R) (k : ℕ) :
    (((1+t • B)-1)^k) *ᵥ (t • u) = t^(k+1) • ((B^k) *ᵥ u) := by
  have h : (1+t • B)-1=t • B := by abel
  rw [h,smul_pow,smul_mulVec_assoc,mulVec_smul,smul_smul,pow_succ]

#print axioms regular_column
end PairRank136
