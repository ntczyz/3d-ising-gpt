import Price208

namespace Saturate208
open Joint207 Cubic206 Finset
open scoped BigOperators
noncomputable section
variable {K R S A E : Type} [Field K] [Field R] [Algebra K R]
    [Field S] [CommRing A] [Field E] [CharZero E] [Algebra R S]
    [Algebra (ZMod 2) K] [Algebra (ZMod 2) R] [Algebra (ZMod 2) S]
    [IsScalarTower (ZMod 2) K R] [IsScalarTower (ZMod 2) R S]
    {T : Tower K R} {L : Link T} {J : Germ E}
variable (M : Bridge L J A S) {r s : ℕ}

/-- The fraction field of the reduction of all integral members of
    the rational jet algebra, defined by an actual numerator and
    denominator. It need not contain the extra unit G. -/
def Sat (x : S) : Prop :=
  ∃ a b : A, Built J (M.emb a) ∧ Built J (M.emb b) ∧
    M.red b ≠ 0 ∧ M.red b * x = M.red a

theorem scaled (v : Fin s → S) (hv : ∀ i, Sat M (v i))
    (li : LinearIndependent R v) :
    ∃ a : Fin s → A, (∀ i, Built J (M.emb (a i))) ∧
      LinearIndependent R (fun i => M.red (a i)) := by
  classical
  choose a b ha hb nz eq using hv
  let d := ∏ i, M.red (b i)
  let t := fun i => (∏ j ∈ univ.erase i, b j) * a i
  have hd : d ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => nz i)
  have e (i) : M.red (t i) = d * v i := by
    rw [show d = (∏ j ∈ univ.erase i, M.red (b j)) * M.red (b i) by
      exact (prod_erase_mul _ _ (mem_univ i)).symm, mul_assoc,eq]
    simp only [t,map_mul,map_prod]
  refine ⟨t,?_,?_⟩
  · intro i B hz hj
    dsimp only [t]
    rw [map_mul,map_prod]
    exact B.mul_mem (B.prod_mem (fun j _ => hb j B hz hj)) (ha i B hz hj)
  rw [Fintype.linearIndependent_iff] at li ⊢
  intro c h i
  apply li c _ i
  apply (mul_eq_zero.mp (show d * (∑ j, c j • v j) = 0 from ?_)).resolve_left hd
  simpa only [e,mul_sum,mul_smul_comm] using h

def ceiling (r : ℕ) := ((r+1)^2*Bridge.cost r + 1)^3*r^2

theorem independent_limit (h : Equation (thermal J) r)
    (v : Fin s → S) (hv : ∀ i, Sat M (v i)) (li : LinearIndependent R v) :
    4*s ≤ ceiling r := by
  obtain ⟨a,ha,la⟩ := scaled M v hv li
  choose k hk using fun i => in_budget h (ha i)
  obtain ⟨n,hn,_⟩ := dyadic (univ.sup k) 1 (by decide)
  rw [one_mul] at hn
  have cap := fixed_price M h n a (fun i =>
    h.B.mono ((le_sup (f := k) (mem_univ i)).trans hn.le) (hk i)) la
  have b : (r+1)^2*(Bridge.cost r*D n)+1 ≤ ((r+1)^2*Bridge.cost r+1)*D n := by
    rw [← mul_assoc,add_mul,one_mul]
    exact Nat.add_le_add_left (pos n) _
  apply le_of_mul_le_mul_right _ (pow_pos (pos n) 3)
  calc
    4*s*D n^3 = s*(4*D n^3) := by ring
    _ ≤ _ := cap
    _ ≤ (((r+1)^2*Bridge.cost r+1)*D n)^3*r^2 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left b _)
    _ = ceiling r * D n^3 := by unfold ceiling; ring

theorem energy_ne (M : Bridge L J A S) : energy J ≠ 0 := by
  have hg : J.G ≠ 0 := by
    intro e
    have h0 := M.inj (show M.emb M.unit = M.emb 0 by rw [M.eG,map_zero,e])
    have hz := M.free.ne_zero 1
    simp [h0] at hz
  have hv : J.v ≠ 0 := by
    intro e
    apply no_first M
    refine ⟨1,⟨⟨fun i => if i = 0 then 0 else 1,0,?_,by simp,?_⟩⟩⟩
    · intro i _
      dsimp only
      split
      · exact Submodule.zero_mem _
      · exact (Grade194.base ℚ _).one _
    · simp [sum_range_succ,e]
  exact div_ne_zero hv hg

theorem finite_index (h : Dep2 J) :
    ∃ b : ℕ, ∀ s, ∀ v : Fin s → S, (∀ i, Sat M (v i)) → LinearIndependent R v → s ≤ b := by
  obtain ⟨r,⟨eq⟩⟩ := energy_cap h (energy_ne M)
  refine ⟨ceiling r / 4,?_⟩
  intro s v hv li
  have := independent_limit M eq v hv li
  omega

theorem no_ode (big : ∀ b : ℕ, ∃ s > b, ∃ v : Fin s → S,
    (∀ i, Sat M (v i)) ∧ LinearIndependent R v) : ¬ Dep2 J := by
  intro he
  obtain ⟨b,hb⟩ := finite_index M he
  obtain ⟨s,hs,v,hv,li⟩ := big b
  exact (not_le_of_gt hs) (hb s v hv li)

#print axioms scaled
#print axioms independent_limit
#print axioms energy_ne
#print axioms finite_index
#print axioms no_ode
end
end Saturate208
