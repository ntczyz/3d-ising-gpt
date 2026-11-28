import LimitWall130

namespace LexStable130

/-- A descending sequence of natural numbers reaches its own minimum. -/
theorem nat_eventual_constant (u : ℕ → ℕ) (step : ∀ n, u (n+1) ≤ u n) :
    ∃ L, ∀ n, L ≤ n → u n = u L := by
  classical
  have ex : ∃ k : ℕ, ∃ n, u n = k := ⟨u 0, 0, rfl⟩
  obtain ⟨L,hL⟩ := Nat.find_spec ex
  refine ⟨L, fun n hn => le_antisymm ((antitone_nat_of_succ_le step) hn) ?_⟩
  rw [hL]
  exact Nat.find_min' ex ⟨n,rfl⟩

/-- The same conclusion holds for a descending integer sequence bounded below. -/
theorem int_eventual_constant (u : ℕ → ℤ) (b : ℤ) (lb : ∀ n, b ≤ u n)
    (step : ∀ n, u (n+1) ≤ u n) :
    ∃ L, ∀ n, L ≤ n → u n = u L := by
  let v := fun n => (u n - b).toNat
  have cast (n : ℕ) : (v n : ℤ) = u n - b := Int.toNat_of_nonneg (sub_nonneg.mpr (lb n))
  have vstep (n : ℕ) : v (n+1) ≤ v n := by
    have c₁ := cast (n+1)
    have c₂ := cast n
    have hn := step n
    omega
  obtain ⟨L,hL⟩ := nat_eventual_constant v vstep
  refine ⟨L, fun n hn => ?_⟩
  have cv := hL n hn
  have c₁ := cast n
  have c₂ := cast L
  omega

/-- If lower coefficients agree, the next integer coefficient can only fall. -/
def LexStep (a : ℕ → ℕ → ℤ) : Prop :=
  ∀ L k, (∀ j, j < k → a (L+1) j = a L j) → a (L+1) k ≤ a L k

/-- All coefficients of a prescribed finite prefix stabilize simultaneously. -/
theorem prefix_eventual (a : ℕ → ℕ → ℤ) (lb : ∀ k, ∃ b, ∀ L, b ≤ a L k)
    (hlex : LexStep a) (k : ℕ) :
    ∃ L, ∀ n, L ≤ n → ∀ j, j < k → a n j = a L j := by
  induction k with
  | zero => exact ⟨0, fun _ _ _ hj => by omega⟩
  | succ k ih =>
    obtain ⟨L,hL⟩ := ih
    obtain ⟨b,hb⟩ := lb k
    have hstep (t : ℕ) : a (L+(t+1)) k ≤ a (L+t) k := by
      apply hlex (L+t) k
      intro j hj
      exact (hL _ (by omega) _ hj).trans (hL _ (by omega) _ hj).symm
    obtain ⟨t,ht⟩ := int_eventual_constant (fun t => a (L+t) k) b (fun _ => hb _) hstep
    refine ⟨L+t,fun n hn j hj => ?_⟩
    by_cases eq : j=k
    · subst j
      have h := ht (n-L) (by omega)
      simpa only [show L+(n-L) = n by omega] using h
    · have lt : j<k := by omega
      exact (hL _ (by omega) _ lt).trans (hL _ (by omega) _ lt).symm

theorem stable_of_lex (a : ℕ → ℕ → ℤ) (lb : ∀ k, ∃ b, ∀ L, b ≤ a L k)
    (hlex : LexStep a) : ∃ c : ℕ → ℤ, LimitWall130.Stable a c := by
  classical
  choose L h using fun k => prefix_eventual a lb hlex (k+1)
  exact ⟨fun k => a (L k) k, fun k => ⟨L k, fun n hn => h k n hn k (by omega)⟩⟩

/-- An integer-valued stable array stays stable under any coefficient map. -/
theorem stable_map {A B : Type*} {a : ℕ → ℕ → A} {c : ℕ → A}
    (h : LimitWall130.Stable a c) (f : A → B) :
    LimitWall130.Stable (fun L k => f (a L k)) (fun k => f (c k)) := by
  intro k
  obtain ⟨L,hL⟩ := h k
  exact ⟨L, fun n hn => congrArg f (hL n hn)⟩

end LexStable130
