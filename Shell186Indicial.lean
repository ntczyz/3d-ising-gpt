import Shell186Minimal

namespace Temp186
open MovingPole148 PowerSeries Finset
open scoped BigOperators
noncomputable section
variable {R I : Type*} [CommRing R] {v : Gauge R}
variable {a : ℕ → ℝ} {D : ℕ → ℕ} {r : I → ℕ}

/-- In the application, at scale exp(h) this reads the Laurent coefficient
    of K^(-h). The map is zero for any other positive scale. -/
structure Readout (v : Gauge R) where
  read : ℝ → R →+ ℝ
  live : ∀ g, g ≠ 0 → 0 < v.w g ∧ read (v.w g) g ≠ 0
  bound : ∀ B g, read B g ≠ 0 → B ≤ v.w g
  product : ∀ B C g h, 0 < B → 0 < C → v.w g ≤ B → v.w h ≤ C →
    read (B*C) (g*h) = read B g * read C h

variable [DecidableEq I] [Fintype I]

/-- The sign from the temperature Euler operator at a pole is included
    in each coefficient of the indicial polynomial. -/
theorem survives (w : Readout v) (dist : Function.Injective r)
    (pos : ∀ n, 0 < a n) (escape : ∀ L, ∃ N, ∀ n ≥ N, L ≤ D n)
    (jet : I → ℕ → R) (cap : ∀ i n, v.w (jet i n) ≤ a n)
    (lead : ∀ n, ∃ t : ℝ, t ≠ 0 ∧ ∀ i, w.read (a n) (jet i n) =
      (-(D n:ℝ))^(r i)*t)
    (g : I → R) (nz : ∃ i, g i ≠ 0) :
    ∃ B : ℝ, 0 < B ∧ ∃ N, ∀ n ≥ N, B*a n ≤ v.w (∑ i, g i * jet i n) := by
  classical
  obtain ⟨i,hi⟩ := nz
  obtain ⟨j,_,top⟩ := exists_max_image univ (fun k => v.w (g k)) ⟨i,mem_univ _⟩
  let B := v.w (g j)
  have bp : 0 < B := (w.live _ hi).1.trans_le (top i (mem_univ i))
  have jnz : g j ≠ 0 := by
    intro bad
    have e : v.w (g j) = 0 := by rw [bad,v.zero]
    exact bp.ne' e
  let c := fun k => w.read B (g k) * (-1:ℝ)^(r k)
  have nc : ∃ k, c k ≠ 0 :=
    ⟨j,mul_ne_zero (w.live _ jnz).2 (pow_ne_zero _ (by norm_num))⟩
  obtain ⟨δ,dp,L,lb⟩ := Growth148.polynomial_lower r dist c nc
  obtain ⟨N,esc⟩ := escape L
  refine ⟨B,bp,N,?_⟩
  intro n hn
  apply w.bound
  rw [map_sum]
  obtain ⟨t,tn,eq⟩ := lead n
  have pol : (∑ k, c k * (D n:ℝ)^(r k)) ≠ 0 :=
    abs_pos.mp (dp.trans_le (lb (D n) (esc n hn)))
  have val : (∑ k, w.read (B * a n) (g k * jet k n)) =
      (∑ k, c k * (D n:ℝ)^(r k)) * t := by
    rw [sum_mul]
    apply sum_congr rfl
    intro k hk
    rw [w.product B (a n) _ _ bp (pos n) (top k hk) (cap k n),eq]
    dsimp only [c]
    rw [neg_eq_neg_one_mul (D n:ℝ),mul_pow]
    ring
  rw [val]
  exact mul_ne_zero pol tn

variable [CharZero R] [IsDomain R]

theorem free_temperature (w : Readout v) (dist : Function.Injective r)
    (h : Growth148.Moment a) (escape : ∀ L, ∃ N, ∀ n ≥ N, L ≤ D n)
    {c : ℝ} (hc : 0 < c) (M : ℕ)
    (fast : ∀ m ≥ M, c * (m:ℝ)^3 ≤ Real.log (a (2*m)))
    (f : I → PowerSeries R)
    (cap : ∀ i n, v.w (coeff R n (f i)) ≤ a n)
    (lead : ∀ n, ∃ t : ℝ, t ≠ 0 ∧ ∀ i, w.read (a n) (coeff R n (f i)) =
      (-(D n:ℝ))^(r i)*t)
    (p : Relation R I) (hb : bounded v p)
    (witness : ∃ u, ev u p ≠ 0) : ev f p ≠ 0 := by
  classical
  intro rel
  obtain ⟨u,hu⟩ := witness
  obtain ⟨q,hq,zero,nz⟩ := reduce f u p hb rel hu
  have some_order : ∃ d, ∃ i, coeff R d (grad f q i) ≠ 0 := by
    by_contra! kill
    obtain ⟨i,hi⟩ := nz
    apply hi
    ext d
    rw [kill d i,map_zero]
  let d := Nat.find some_order
  have lo : ∀ i, ∀ m < d, coeff R m (grad f q i) = 0 := by
    intro i m hm
    by_contra nn
    exact Nat.find_min some_order hm ⟨i,nn⟩
  obtain ⟨B,bp,N,live⟩ := survives w dist h.pos escape
    (fun i n => coeff R n (f i)) cap lead
    (fun i => coeff R d (grad f q i)) (Nat.find_spec some_order)
  have hf : jetBound v a f := by
    intro i
    exact ⟨1,0,one_pos,by intro k; simpa using cap i k⟩
  exact obstruction h hf hc M fast q hq d lo bp N live zero

#print axioms survives
#print axioms free_temperature
end
end Temp186
