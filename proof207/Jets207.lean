import NoEquation207
import Rise207

namespace Joint207
open Grade194 Cubic206 Finset
open scoped BigOperators
noncomputable section
variable {K R S A E : Type} [Field K] [Field R] [Algebra K R]
    [Field S] [CommRing A] [Field E] [CharZero E] [Algebra R S]
    [Algebra (ZMod 2) K] [Algebra (ZMod 2) R] [Algebra (ZMod 2) S]
    [IsScalarTower (ZMod 2) K R] [IsScalarTower (ZMod 2) R S]
    {T : Tower K R} {L : Link T} {J : Germ E}

theorem no_second (M : Bridge L J A S) : ¬ Dep [J.v,J.G,J.z] J.q := by
  have hg : J.G ≠ 0 := by
    intro e
    have h0 := M.inj (show M.emb M.unit = M.emb 0 by rw [M.eG,map_zero,e])
    have hz := M.free.ne_zero 1
    simp [h0] at hz
  intro h
  have hp : Dep J.inputs J.q := h.reorder (by
    intro y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl <;> simp [Germ.inputs])
  obtain ⟨_,p,sep⟩ := Rel.separable hp
  exact no_equation M (J.model p sep hg)

theorem no_first (M : Bridge L J A S) : ¬ Dep [J.G,J.z] J.v := by
  intro h
  have hn : Next J.f [J.G,J.z] J.v := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · rw [J.dG]
      exact gen _ ℚ (by simp)
    · rw [J.dz]
      exact (base ℚ _).one _
  exact no_second M (J.dv ▸ h.rise hn)

theorem no_zero (M : Bridge L J A S) : ¬ Dep [J.z] J.G := by
  intro h
  have hn : Next J.f [J.z] J.G := by
    intro x hx
    have he : x = J.z := by simpa using hx
    rw [he,J.dz]
    exact (base ℚ _).one _
  exact no_first M (J.dG ▸ h.rise hn)

theorem coeff_zero {xs : List E} {x : E} (h : ¬ Dep xs x)
    (c : ℕ → E) (k m : ℕ) (hc : ∀ i ≤ m, c i ∈ (base ℚ xs).atN k)
    (he : ∑ i ∈ range (m+1), c i*x^i = 0) : ∀ i ≤ m, c i = 0 := by
  induction m with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    simpa using he
  | succ m ih =>
    have ht : c (m+1) = 0 := by
      by_contra hn
      exact h ⟨m+1,⟨⟨c,k,hc,hn,he⟩⟩⟩
    rw [sum_range_succ,ht,zero_mul,add_zero] at he
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with e|lt
    · exact e.symm ▸ ht
    · exact ih (fun j hj => hc j (by omega)) he i (by omega)

theorem polynomial_mem {xs : List E} (x : E) {n : ℕ} (c : ℕ → E)
    (hc : ∀ i ≤ n, c i ∈ (base ℚ xs).atN n) :
    ∑ i ∈ range (n+1), c i*x^i ∈ (base ℚ (x::xs)).atN n := by
  apply Submodule.sum_mem
  intro i hi
  exact atom (hc i (Nat.le_of_lt_succ (mem_range.mp hi))) (mem_range.mp hi)

/-- Rectangular coefficient test for an entirely arbitrary polynomial
    in G, its first derivative and its second derivative over Q[z].
    Coefficients and exponents may be padded with zeros to one cutoff. -/
theorem independent_jets (M : Bridge L J A S) (n : ℕ) (c : ℕ → ℕ → ℕ → E)
    (hc : ∀ i ≤ n, ∀ j ≤ n, ∀ k ≤ n, c i j k ∈ (base ℚ [J.z]).atN n)
    (h0 : ∑ i ∈ range (n+1), (∑ j ∈ range (n+1),
      (∑ k ∈ range (n+1), c i j k*J.G^k)*J.v^j)*J.q^i = 0) :
    ∀ i ≤ n, ∀ j ≤ n, ∀ k ≤ n, c i j k = 0 := by
  let a := fun i j => ∑ k ∈ range (n+1), c i j k*J.G^k
  let b := fun i => ∑ j ∈ range (n+1), a i j*J.v^j
  have ha (i) (hi : i ≤ n) (j) (hj : j ≤ n) : a i j ∈ (base ℚ [J.G,J.z]).atN n :=
    polynomial_mem J.G _ (hc i hi j hj)
  have hb (i) (hi : i ≤ n) : b i ∈ (base ℚ [J.v,J.G,J.z]).atN n :=
    polynomial_mem J.v _ (ha i hi)
  intro i hi j hj
  have eb := coeff_zero (no_second M) b n n hb h0 i hi
  have ea := coeff_zero (no_first M) (a i) n n (ha i hi) eb j hj
  exact coeff_zero (no_zero M) (c i j) n n (hc i hi j hj) ea

#print axioms no_second
#print axioms no_first
#print axioms no_zero
#print axioms coeff_zero
#print axioms independent_jets
end
end Joint207
