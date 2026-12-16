import Clear206

namespace Cubic206
noncomputable section
variable {K R : Type} [Field K] [Field R] [Algebra K R]

theorem Place.power_cap (P : Place R) {x : R} (h : x ∈ P.A) (k : ℕ) :
    P.p (x^k) ≤ k*P.p x := by
  induction k with
  | zero => simp [P.one]
  | succ k ih =>
    rw [pow_succ,Nat.succ_mul]
    exact (P.mul_cap (P.A.pow_mem h _) h).trans (Nat.add_le_add_right ih _)

namespace Link
variable {T : Tower K R} (L : Link T)

theorem jet_pole (n j : ℕ) (hj : j < D n) :
    L.z^j * L.B j ∈ (T.P n).A ∧
    (T.P n).p (L.z^j * L.B j) ≤ D n * (4*D n+3) * j := by
  let C := (T.P n).band (D n) (D n*(4*D n+3))
  have hy : T.y ∈ C.W 1 := by
    intro _
    refine ⟨T.yA n,?_⟩
    rw [Tower.y,T.yp]
    nlinarith [Nat.zero_le ((D n)^2)]
  have hs : ∀ i, T.S i ∈ C.W i := by
    intro i hi
    refine ⟨T.reg n i hi,?_⟩
    rw [mul_assoc]
    exact T.bound _ _ hi
  exact L.backward C hy hs j hj

end Link
namespace Tower
variable (T : Tower K R)

def delta := T.y*(1+T.y)
def cap (n : ℕ) := (T.P n).band (4*D n) (D n * (4*D n+5))

theorem oneY (n : ℕ) :
    1+T.y ∈ (T.P n).A ∧ (T.P n).p (1+T.y) ≤ D n := by
  have h := (T.P n).add (T.P n).A.one_mem (T.yA n)
  rw [(T.P n).one,T.yp,max_eq_right (Nat.zero_le _)] at h
  exact ⟨(T.P n).A.add_mem (T.P n).A.one_mem (T.yA n),h⟩

theorem delta_in (n : ℕ) : T.delta ∈ (T.cap n).W 1 := by
  intro _
  obtain ⟨ha,hp⟩ := T.oneY n
  refine ⟨(T.P n).A.mul_mem (T.yA n) ha,?_⟩
  apply ((T.P n).mul_cap (T.yA n) ha).trans
  rw [T.yp]
  nlinarith [Nat.zero_le ((D n)^2)]
end Tower

namespace Link
variable {T : Tower K R} (L : Link T)

theorem delta_z : T.delta*L.z = T.y^2 := by
  rw [Tower.delta,mul_assoc,mul_comm (1+T.y),L.coord,pow_two]

theorem delta_coord (n : ℕ) : T.delta*L.z ∈ (T.cap n).W 1 := by
  intro _
  rw [L.delta_z]
  refine ⟨(T.P n).A.pow_mem (T.yA n) _,?_⟩
  rw [Tower.y,(T.P n).power (T.yA n) T.y0,T.yp]
  nlinarith [Nat.zero_le ((D n)^2)]

theorem delta_frob (j : ℕ) :
    T.delta^(4*j) * L.g (4*j) = (1+T.y)^(2*(4*j)) * (L.z^j * L.B j)^4 := by
  have h : (1+T.y)^2 * L.z = T.delta := by
    rw [pow_two,mul_assoc,mul_comm (1+T.y) L.z,L.coord,mul_comm]
    rfl
  rw [L.frob,mul_pow,←pow_mul,mul_comm j 4,pow_mul (1+T.y) 2,
    ←mul_assoc,←mul_pow,h]

theorem delta_g (n i : ℕ) : T.delta^i * L.g i ∈ (T.cap n).W i := by
  by_cases h : 4 ∣ i
  · obtain ⟨j,rfl⟩ := h
    intro hi
    rw [L.delta_frob]
    obtain ⟨ha,pa⟩ := T.oneY n
    obtain ⟨hb,pb⟩ := L.jet_pole n j (by omega)
    have h1 := (T.P n).A.pow_mem ha (2*(4*j))
    have h2 := (T.P n).A.pow_mem hb 4
    refine ⟨(T.P n).A.mul_mem h1 h2,?_⟩
    apply ((T.P n).mul_cap h1 h2).trans
    apply (Nat.add_le_add (((T.P n).power_cap ha _).trans (Nat.mul_le_mul_left _ pa))
      (((T.P n).power_cap hb _).trans (Nat.mul_le_mul_left _ pb))).trans
    exact le_of_eq (by ring)
  · rw [L.rest i h,mul_zero]
    exact (T.cap n).zero i

/-- A single denominator works for the whole weight space, not only for
    each derivative taken separately. -/
theorem common (n m : ℕ) (hm : m < 4*D n) {x : R} (hx : x ∈ L.G.W m) :
    T.delta^m * x ∈ (T.P n).A ∧
    (T.P n).p (T.delta^m * x) ≤ D n * (4*D n+5) * m := by
  let C := (T.cap n).pull (RingHom.id R) (T.delta_in n)
  have hz : L.z ∈ C.W 1 := by
    change T.delta^1 * L.z ∈ (T.cap n).W (1*1)
    rw [pow_one]
    exact L.delta_coord n
  have hg (i) : L.g i ∈ C.W i := by
    change T.delta^i * L.g i ∈ (T.cap n).W (i*1)
    rw [mul_one]
    exact L.delta_g n i
  have h : T.delta^m * x ∈ (T.cap n).W (m*1) := hx C hz hg
  rw [mul_one] at h
  exact h hm

#print axioms jet_pole
#print axioms delta_z
#print axioms delta_frob
#print axioms delta_g
#print axioms common
end Link
end
end Cubic206
