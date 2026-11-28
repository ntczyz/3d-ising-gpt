import Bands34
import Mathlib.Data.Finset.Lattice
namespace BandLimit34
open Filter
open scoped BigOperators Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def dotRow (G : ι → ι → ℝ) (v : ι → ℝ) (i : ι) := ∑ j, G i j*v j
theorem row_limit {g : ℕ → ι → ι → ℝ} {v : ℕ → ι → ℝ}
    {G : ι → ι → ℝ} {V : ι → ℝ}
    (hg : ∀ i j, Tendsto (fun n => g n i j) atTop (𝓝 (G i j)))
    (hv : ∀ i, Tendsto (fun n => v n i) atTop (𝓝 (V i))) (i : ι) :
    Tendsto (fun n => dotRow (g n) (v n) i) atTop (𝓝 (dotRow G V i)) :=
  tendsto_finset_sum _ (fun j _ => (hg i j).mul (hv j))
theorem triangular_support (d : ι → ℕ) (k : ℕ) (G : ι → ι → ℝ) (V : ι → ℝ)
    (diag : ∀ i, G i i=1) (upper : ∀ i j, j≠i → d j≤d i → G i j=0)
    (h : ∀ i, k<d i → dotRow G V i=0) : ∀ i, k<d i → V i=0 := by
  classical
  intro i hi
  by_contra hn
  let S := Finset.univ.filter (fun j => k<d j ∧ V j≠0)
  have mem (j) : j∈S ↔ k<d j ∧ V j≠0 := by simp [S]
  obtain ⟨m,hm,maximal⟩ := Finset.exists_max_image S d ⟨i,(mem i).2 ⟨hi,hn⟩⟩
  have hh := h m ((mem m).1 hm).1
  unfold dotRow at hh
  rw [Finset.sum_eq_single m] at hh
  · rw [diag,one_mul] at hh
    exact ((mem m).1 hm).2 hh
  · intro j _ hj
    by_cases le : d j ≤ d m
    · rw [upper m j hj le,zero_mul]
    · by_cases hz : V j=0
      · simp [hz]
      · have hmk := ((mem m).1 hm).1
        exact (le (maximal j ((mem j).2 ⟨by omega,hz⟩))).elim
  · simp
theorem small_power (t : ℕ → ℝ) (h : Tendsto t atTop (𝓝 0)) (a : ℕ) (ha : a≠0) :
    Tendsto (fun n => t n^a) atTop (𝓝 0) := by simpa [zero_pow ha] using h.pow a
-- S=F D, G=inverse F. The eigenvalue is t^k times r_n with r_n -> 1.
theorem supported (d : ι → ℕ) (k : ℕ) (t r : ℕ → ℝ) (v : ℕ → ι → ℝ)
    (g : ℕ → ι → ι → ℝ) (V : ι → ℝ) (G : ι → ι → ℝ)
    (ht : Tendsto t atTop (𝓝 0)) (hr : Tendsto r atTop (𝓝 1))
    (tn : ∀ n, t n ≠ 0) (rn : ∀ n, r n≠0)
    (hg : ∀ i j, Tendsto (fun n => g n i j) atTop (𝓝 (G i j)))
    (hv : ∀ i, Tendsto (fun n => v n i) atTop (𝓝 (V i)))
    (diag : ∀ i, G i i=1) (upper : ∀ i j, j≠i → d j≤d i → G i j=0)
    (eqn : ∀ n i, t n^(d i)*v n i=t n^k*r n*dotRow (g n) (v n) i) :
    ∀ i, d i ≠ k → V i=0 := by
  have high (i : ι) (hi : k<d i) : dotRow G V i=0 := by
    have eq (n) : dotRow (g n) (v n) i=t n^(d i-k)*v n i/r n := by
      apply (eq_div_iff (rn n)).2
      apply mul_left_cancel₀ (pow_ne_zero k (tn n))
      have he := eqn n i
      rw [show d i=k+(d i-k) by omega,pow_add] at he
      linarith only [he]
    have lim := ((small_power t ht _ (by omega : d i-k≠0)).mul (hv i)).div hr (by norm_num)
    have l : Tendsto (fun n => dotRow (g n) (v n) i) atTop (𝓝 0) := by simpa [eq] using lim
    exact tendsto_nhds_unique (row_limit hg hv i) l
  intro i hi
  by_cases lt : d i<k
  · have eq (n) : v n i=t n^(k-d i)*r n*dotRow (g n) (v n) i := by
      apply mul_left_cancel₀ (pow_ne_zero (d i) (tn n))
      have he := eqn n i
      rw [show k=d i+(k-d i) by omega,pow_add] at he
      linarith only [he]
    have l := ((small_power t ht _ (by omega : k-d i≠0)).mul hr).mul (row_limit hg hv i)
    have lim : Tendsto (fun n => v n i) atTop (𝓝 0) := by
      convert l using 1
      · funext n; exact eq n
      · simp
    exact tendsto_nhds_unique (hv i) lim
  · exact triangular_support d k G V diag upper high i (by omega)
theorem vacuum_limit (e : ι) (k : ℕ) (t r : ℕ → ℝ) (v : ℕ → ι → ℝ)
    (g : ℕ → ι → ι → ℝ) (V : ι → ℝ) (G : ι → ι → ℝ)
    (tn : ∀ n, t n ≠ 0) (hr : Tendsto r atTop (𝓝 1))
    (hg : ∀ i j, Tendsto (fun n => g n i j) atTop (𝓝 (G i j)))
    (hv : ∀ i, Tendsto (fun n => v n i) atTop (𝓝 (V i)))
    (eqn : ∀ n, v n e=t n^k*r n*dotRow (g n) (v n) e) :
    Tendsto (fun n => v n e/t n^k) atTop (𝓝 (dotRow G V e)) := by
  have he : (fun n => v n e/t n^k)=(fun n => r n*dotRow (g n) (v n) e) := by
    funext n
    apply (div_eq_iff (pow_ne_zero k (tn n))).2
    rw [eqn n]
    ring
  rw [he]
  simpa using hr.mul (row_limit hg hv e)
end BandLimit34

