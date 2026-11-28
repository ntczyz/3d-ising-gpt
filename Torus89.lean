import Period88

namespace Torus89

-- Polynomial under the radical after integration over the second cosine.
theorem half_angle (a c x : ℝ) :
    ((1+x^2)-2*a*(1-x^2))^2-4*(a*(1+x^2)+2*c*(1-x^2))^2 =
      ((1-4*a-4*c)+(1+4*c)*x^2)*((1+4*c)+(1+4*a-4*c)*x^2) := by ring

theorem legendre_parameter (a c : ℝ) :
    (1+4*c)^2-(1-4*a-4*c)*(1+4*a-4*c)=16*(a^2+c) := by ring

-- Ordinary central binomials, kept over Q to avoid truncated division.
def C (k : ℕ) : ℚ := Period88.central k
theorem step (k : ℕ) : ((k:ℚ)+1)*C (k+1)=2*(2*k+1)*C k := by
  unfold C
  exact_mod_cast Period88.central_step k

-- F_n(w) has coefficient C(n+k) C(k). The recurrence below is its
-- coefficient at degree k+1. The degree-zero boundary is step n.
theorem elliptic_moments (n k : ℕ) :
    2*(2*(n:ℚ)+1)*C (n+k+1)*C (k+1)+2*(2*n+3)*C (n+k+2)*C k =
      (n+1)*C (n+k+2)*C (k+1)+16*(n+1)*C (n+k+1)*C k := by
  have h := step (n+k+1)
  push_cast at h
  have hn : (n:ℚ)+k+1+1 ≠ 0 := by positivity
  have hk : (k:ℚ)+1 ≠ 0 := by positivity
  have l : C (n+k+2)=2*(2*((n:ℚ)+k+1)+1)*C (n+k+1)/((n:ℚ)+k+1+1) :=
    (eq_div_iff hn).2 (by linarith only [h])
  have r : C (k+1)=2*(2*(k:ℚ)+1)*C k/((k:ℚ)+1) :=
    (eq_div_iff hk).2 (by linarith only [step k])
  rw [l,r]
  field_simp [hn,hk]
  ring

-- Eliminate all pairs of factors UV under the simple resolvent.
theorem mixed_reduce (u v w : ℚ) (safe : 1-w*(u*v) ≠ 0) (m : ℕ) :
    (w*(u*v))^m/(1-w*(u*v)) =
      1/(1-w*(u*v))-∑ j ∈ Finset.range m, (w*(u*v))^j := by
  induction m with
  | zero => simp
  | succ m h =>
    rw [Finset.sum_range_succ]
    have hstep : (w*(u*v))^(m+1)/(1-w*(u*v)) =
        (w*(u*v))^m/(1-w*(u*v))-(w*(u*v))^m := by
      rw [pow_succ]; field_simp [safe]; ring
    rw [hstep,h]
    ring

-- Eliminate P'' from B+2wB' using the Picard-Fuchs relation.
theorem physical_insertion (w p q r : ℝ)
    (pf : w*(1-16*w)*r+(1-32*w)*q=4*p) :
    (4*p-(1-16*w)*q)+2*w*(20*q-(1-16*w)*r)=(1-8*w)*q-4*p := by
  linarith only [pf]

end Torus89

namespace Torus89
-- Constant term of (17-(1+x+1/x)(1+y+1/y))^(p-1). Use factorial
-- binomials to keep these finite native computations inexpensive.
def bc (n j : ℕ) := n.factorial/(j.factorial*(n-j).factorial)
def trinomial (j : ℕ) := ((List.range (j/2+1)).map
    (fun k => bc j (2*k)*bc (2*k) k)).sum
def mixedCT (p : ℕ) : ℤ := ((List.range p).map fun j =>
    (-1:ℤ)^j * bc (p-1) j * (17:ℤ)^(p-1-j) * (trinomial j : ℤ)^2).sum

def traceMixed (p : ℕ) : ℤ :=
  let row := fun x => ((List.range p).filter (fun y =>
    (y:ℤ)^2 % p = ((x:ℤ)*(x-25:ℤ)*(x-17:ℤ)) % p)).length
  (p:ℤ)-(((List.range p).map row).sum : ℕ)
def samples := [3,7,11,13,19,23,29,31,37,41]
theorem mixed_arithmetic : samples.map traceMixed=[0,0,0,-2,-4,-8,2,-8,2,2] ∧
    samples.all (fun p => (traceMixed p-(-1:ℤ)^((p-1)/2)*mixedCT p)%(p:ℤ)==0)=true := by
  native_decide

end Torus89
