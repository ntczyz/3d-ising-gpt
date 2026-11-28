import Boundary82
namespace Area83

-- Tilt the choice of odd parity in both incident stars by z.
theorem tilt (E O u z : ℝ) (hE : 0 < E) (hu : 0 ≤ u) (hu' : u < 1)
    (hO : |O| ≤ u*E) (hz : 1 ≤ z) (safe : z*u ≤ 1) :
    0 ≤ E+z*O ∧ 0 < E+O ∧ (E+z*O)/(E+O) ≤ (1+z*u)/(1+u) := by
  rw [abs_le] at hO
  have hp : 0 < E+O := by nlinarith [mul_pos (sub_pos.mpr hu') hE]
  refine ⟨?_,hp,?_⟩
  · nlinarith [mul_nonneg (show 0≤z by linarith) (show 0≤O+u*E by linarith),
      mul_nonneg (sub_nonneg.mpr safe) hE.le]
  · apply (div_le_div_iff hp (by positivity)).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hO.2)]

-- Uniform over a compact interval of t, or choose alpha and z for one t.
theorem constants :
    let t : ℚ := 11/50
    let u := ((3*t+t^3)/(1+3*t^2))^2
    u < 7/20 ∧ (61/54 : ℚ)^3/(3/2) < 1 ∧
    (3/2 : ℚ)^3/(1/2) < 8 := by native_decide

theorem bridge {ι : Type*} [Fintype ι] (T : ι → ι → ℝ) (v : ι → ℝ)
    (a b lam : ℝ) (one zero : ι) (h1 : v one=1)
    (vpos : ∀ i, 0 < v i) (hlam : 0 < lam) (ha : 0≤a) (hb : 0≤b)
    (lower : ∀ i j, a ≤ T i j) (upper : ∀ i j, T i j ≤ b)
    (perron : ∀ i, lam*v i = ∑ j, T i j*v j) :
    a ≤ b*v zero := by
  have s1 : lam ≤ b*(∑ j, v j) := by
    calc
      lam = lam*v one := by rw [h1,mul_one]
      _ = _ := perron one
      _ ≤ _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (upper one j) (vpos j).le)
  have s0 : a*(∑ j, v j) ≤ lam*v zero := by
    rw [perron,Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (lower zero j) (vpos j).le)
  apply (mul_le_mul_left hlam).mp
  nlinarith [mul_le_mul_of_nonneg_left s1 ha,mul_le_mul_of_nonneg_left s0 hb]

-- The independent pair toggles of a spanning tree can be decoded by leaf removal.
def treeBoundary (parents : List Nat) (mask : Nat) : Nat :=
  parents.enum.foldl (fun b (j,p) => if mask.testBit j then
    Nat.xor b (2^(j+1)+2^p) else b) 0
theorem small_tree :
    let keys := (List.range 256).map (treeBoundary [0,1,0,3,4,3,6,7])
    keys.eraseDups.length=256 := by native_decide

-- A snake through all sites suffices. Its first n-1 parity changes uniquely
-- decode the chosen squares, regardless of their overlapping spatial edges.
theorem snake_injective : Function.Injective (Shell81.charges false) := by
  intro a b e
  simpa only [Shell81.encode] using congrArg (Shell81.flips false) e

theorem sector_mass {ι : Type*} [DecidableEq ι] (s : Finset ι) (w r : ℝ)
    (mass : Finset ι → ℝ) (h : ∀ a ∈ s.powerset, w*r^a.card ≤ mass a) :
    w*(1+r)^s.card ≤ ∑ a ∈ s.powerset, mass a := by
  have eqn : (1+r)^s.card = ∑ a ∈ s.powerset, r^a.card := by
    simpa [add_comm] using Finset.prod_add (fun _ : ι => r) (fun _ : ι => (1:ℝ)) s
  rw [eqn,Finset.mul_sum]
  exact Finset.sum_le_sum h

open scoped BigOperators
def evolve {ι : Type*} [Fintype ι] (T : ι → ι → ℝ) (f : ι → ℝ) : ℕ → ι → ℝ
  | 0 => f
  | k+1 => fun i => ∑ j, T i j*evolve T f k j

theorem pinned_paths {ι : Type*} [Fintype ι] [DecidableEq ι] (T : ι → ι → ℝ)
    (v : ι → ℝ) (a lam : ℝ) (o : ι) (ha : 0≤a)
    (lower : ∀ i j, a ≤ T i j) (hv : ∀ i, v i≤1)
    (eig : ∀ i, ∑ j, T i j*v j = lam*v i) (k : ℕ) (i : ι) :
    a*lam^k*v i ≤ evolve T (fun j => if j=o then 1 else 0) (k+1) i := by
  classical
  induction k generalizing i with
  | zero =>
    simp only [pow_zero,mul_one,evolve]
    simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    exact le_trans (by nlinarith [mul_nonneg ha (sub_nonneg.mpr (hv i))]) (lower i o)
  | succ k ih =>
    calc
      _ = (a*lam^k)*(∑ j, T i j*v j) := by rw [eig,pow_succ]; ring
      _ = ∑ j, T i j*(a*lam^k*v j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ ≤ _ := Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_left (ih j) (ha.trans (lower i j)))

-- The comparison is made at one finite length m; no interchange of m with a union bound.
theorem finite_to_growth (lam keep c ε : ℝ) (m : ℕ)
    (hl : 0<lam) (hk : 0<keep) (hc : 0<c) (hε : 0<ε)
    (hm : 1 ≤ 4*ε*(m:ℝ)) (small : keep ≤ lam)
    (paths : c*lam^m ≤ 2*keep^m) :
    Real.log (lam/keep) ≤ 4*ε*(Real.log 2-Real.log c) := by
  have h := Real.log_le_log (mul_pos hc (pow_pos hl _)) paths
  rw [Real.log_mul hc.ne' (pow_pos hl _).ne',
      Real.log_mul (by norm_num : (2:ℝ)≠0) (pow_pos hk _).ne',
      Real.log_pow,Real.log_pow] at h
  have hp : 0 ≤ Real.log lam-Real.log keep := sub_nonneg.mpr (Real.log_le_log hk small)
  have h' : (m:ℝ)*(Real.log lam-Real.log keep) ≤ Real.log 2-Real.log c := by linarith
  rw [Real.log_div hl.ne' hk.ne']
  calc
    _ ≤ (4*ε*(m:ℝ))*(Real.log lam-Real.log keep) := by
      nlinarith [mul_nonneg hp (sub_nonneg.mpr hm)]
    _ = (4*ε)*((m:ℝ)*(Real.log lam-Real.log keep)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h' (by positivity)
end Area83
