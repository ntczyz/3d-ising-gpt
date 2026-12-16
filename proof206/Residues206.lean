import Pivot206

namespace Cubic206
open scoped BigOperators
noncomputable section

theorem mod_gap {a b d : ℕ} (le : b ≤ a) (h : a % d = b % d) :
    ∃ k, k*d + b = a := by
  refine ⟨a/d-b/d,?_⟩
  have h₁ := Nat.mod_add_div' a d
  have h₂ := Nat.mod_add_div' b d
  rw [mul_comm (_-_) d, Nat.mul_sub_left_distrib,mul_comm d (a/d),mul_comm d (b/d)]
  omega

namespace Place
variable {K R : Type} [Field K] [Field R] [Algebra K R]
variable (P : Place R)

/-- At a totally ramified point of degree d, a bounded frame over the
    rational function field supplies one pivot in every residue class.
    This proof does not need a genus or a Riemann-Roch input. -/
theorem exact_pole {d B : ℕ} (hd : 0 < d) (t : K)
    (hy : algebraMap K R t ∈ P.A) (hn : algebraMap K R t ≠ 0)
    (ps : P.p (algebraMap K R t) = d)
    {v : Fin d → R} (hv : LinearIndependent K v)
    (ha : ∀ i, v i ∈ P.A) (hp : ∀ i, P.p (v i) ≤ B) :
    ∀ m ≥ B, ∃ x ∈ P.A, x ≠ 0 ∧ P.p x = m := by
  obtain ⟨u,hu,ua,up,red⟩ := reduced_frame P.A P.p B hv ha hp
  have shift (j : Fin d) (k : ℕ) :
      (t^k) • u j ∈ P.A ∧ (t^k) • u j ≠ 0 ∧
      P.p ((t^k) • u j) = k*d + P.p (u j) := by
    rw [Algebra.smul_def,map_pow]
    refine ⟨P.A.mul_mem (P.A.pow_mem hy _) (ua j),
      mul_ne_zero (pow_ne_zero _ hn) (hu.ne_zero j),?_⟩
    rw [P.mul (P.A.pow_mem hy _) (ua j) (pow_ne_zero _ hn) (hu.ne_zero j),
      P.power hy hn, ps]
  let f : Fin d → Fin d := fun i => ⟨P.p (u i) % d, Nat.mod_lt _ hd⟩
  have no {i j : Fin d} (hne : i ≠ j) (he : f i = f j)
      (hle : P.p (u j) ≤ P.p (u i)) : False := by
    obtain ⟨k,hk⟩ := mod_gap (d := d) hle (congrArg Fin.val he)
    obtain ⟨h1,h2,h3⟩ := shift j k
    obtain ⟨n,h⟩ := red i j hne (t^k) h1
    exact (not_lt_of_ge h) (P.drop (ua i) h1 (hu.ne_zero i) h2
      (h3.trans hk).symm n)
  have hi : Function.Injective f := by
    intro i j h
    by_contra hij
    rcases le_total (P.p (u j)) (P.p (u i)) with he|he
    · exact no hij h he
    · exact no (Ne.symm hij) h.symm he
  intro m hm
  obtain ⟨i,h⟩ := Finite.surjective_of_injective hi ⟨m%d,Nat.mod_lt _ hd⟩
  obtain ⟨k,hk⟩ := mod_gap (d := d) ((up i).trans hm) (congrArg Fin.val h.symm)
  obtain ⟨h1,h2,h3⟩ := shift i k
  exact ⟨_,h1,h2,h3.trans hk⟩

#print axioms exact_pole
end Place
end
end Cubic206
