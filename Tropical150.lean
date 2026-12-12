import Tropical149

/-! A moving pair of holes at the next inverse power. The coordinates of
the pairing lemmas on a left shell are outward distance and ordinate. -/
namespace Tropical150
open Tropical149

-- A shell hole that can survive the following step avoids every
-- parent of its ordinary pairing. These parents have complementary
-- parities on the two sides of zero.
theorem survival_parity (r y : ℤ) (lo : -(r+1) < y) (hi : y < r+1)
    (survives : ∀ x : ℤ, -(r+1) ≤ x → x < r+2 →
       (x+r+1)%2=0 → par x ≠ y) :
    y ≠ 0 ∧ (y < 0 → (y-r-1)%2=0) ∧ (0 < y → (y-r)%2=0) := by
  have a : y < 0 → (y-r-1)%2=0 := by
    intro neg
    by_contra bad
    have h := survives (y-1) (by omega) (by omega) (by omega)
    unfold par at h
    split at h <;> omega
  have b : 0 ≤ y → (y-r)%2=0 := by
    intro pos
    by_contra bad
    have h := survives y (by omega) (by omega) (by omega)
    unfold par at h
    split at h <;> omega
  have c : y ≠ 0 := by
    intro e
    have hh := b (by omega)
    have h := survives (-1) (by omega) (by omega) (by omega)
    unfold par at h
    split at h <;> omega
  exact ⟨c,a,fun p => b (by omega)⟩

-- With two deleted sites c,y in [-r,r+1], the first and last
-- surviving chain segments both have even length. Therefore the new
-- hole can only move toward the centre, relative to c.
theorem inward (r y c z : ℤ)
    (neg : y < 0 → (y-r-1)%2=0)
    (pos : 0 < y → (y-r)%2=0)
    (sides : (y<c ∧ (y+r)%2=0) ∨ (c<y ∧ (r+1-y)%2=0))
    (locality : ab c ≤ ab z + 2) :
    r-1-ab z ≤ r+1-ab y := by
  unfold ab at *
  split_ifs at * <;> omega

-- Inserted two-step progression. Inputs have holes g_r and
-- L_(r-1)(-j), with r even. Use the parent at -j-1 to cover
-- the latter and c=-j-1 on shell r+1. The surviving new hole is -k.
theorem two_step (r j k : ℤ) (even : r%2=0)
    (jo : j%2=1) (ko : k%2=1) (kp : 1≤k) (kj : k<j) (jr : j≤r-3) :
    near (site r (-j-1)) (site (r-1) (-j)) ∧
    near (site r (-j-1)) (site (r+1) (-j-1)) ∧
    -r < -j-1 ∧ -j-1 < -k ∧
    0 ≤ r-j-1 ∧ (r-j-1)%2=0 ∧
    0 ≤ j-k ∧ (j-k)%2=0 ∧
    0 ≤ r+1+k ∧ (r+1+k)%2=0 ∧
    (∀ y : ℤ, y+1 < -j-1 ∨ -j-1<y → par y ≠ -j-1) ∧
    (∀ i : ℤ, par (-(r+1)+2*i) ≠ -k) := by
  refine ⟨?_,?_,by omega,by omega,by omega,by omega,by omega,by omega,
      by omega,by omega,?_,?_⟩
  · simp only [site,near,ab]
    split_ifs <;> omega
  · simp only [site,near,ab]
    split_ifs <;> omega
  · intro y h
    unfold par
    split <;> omega
  · intro i
    unfold par
    split <;> omega

theorem bits (s pairs : ℤ) (h : 2*pairs=4*s+2) :
    (2*s^2-2)-pairs = (2*s^2-2)-(2*s+1) := by omega

theorem block_length (n : ℕ) :
    4+2*n=2*(n+1)+2 := by omega

-- A shell output requires one forced continuation. Every reset
-- consumes at least one separate step.
theorem span (steps jumps resets idle : ℕ)
    (count : steps=jumps+resets+idle)
    (follow : jumps≤idle+1) :
    2*jumps+resets ≤ steps+1 := by omega

-- Every terminal point of the clean channel contains an entire
-- closed neighbourhood of either root. Toggling any edge out of
-- a leading configuration leaves a hole in that neighbourhood.
theorem closed_ball (s t : ℤ × ℤ → Prop) (p q a : ℤ × ℤ)
    (edge : near p q) (lost : ¬s a)
    (old : ∀ x, near a x → s x)
    (gain : t a) (all : ∀ x, near a x → t x)
    (fixed : ∀ x, x≠p → x≠q → (s x ↔ t x))
    (flip : (t p ↔ ¬s p) ∧ (t q ↔ ¬s q)) : False := by
  by_cases h : a=p
  · subst a
    exact (flip.2.mp (all q edge)) (old q edge)
  by_cases k : a=q
  · subst a
    have rev : near q p := by
      unfold near ab at *
      split_ifs at * <;> omega
    exact (flip.1.mp (all p rev)) (old p rev)
  exact lost ((fixed a h k).mpr gain)

-- A single nearest-neighbour toggle cannot both restore a root and
-- remove a non-neighbouring, interior site.
theorem separated (s t : ℤ × ℤ → Prop) (p q a b : ℤ × ℤ)
    (edge : near p q) (far : ¬near a b)
    (lost : ¬s a) (old : s b) (gain : t a) (gone : ¬t b)
    (fixed : ∀ x, x≠p → x≠q → (s x ↔ t x)) : False := by
  have h : a=p ∨ a=q := by
    by_cases hp : a=p
    · exact Or.inl hp
    by_cases hq : a=q
    · exact Or.inr hq
    exact False.elim (lost ((fixed a hp hq).mpr gain))
  have k : b=p ∨ b=q := by
    by_cases hp : b=p
    · exact Or.inl hp
    by_cases hq : b=q
    · exact Or.inr hq
    exact False.elim (gone ((fixed b hp hq).mp old))
  rcases h with h|h <;> rcases k with k|k <;> subst a <;> subst b
  · exact lost old
  · exact far edge
  · apply far
    unfold near ab at *
    split_ifs at * <;> omega
  · exact lost old

theorem gaps (r : ℤ) (lo : 2≤r) :
    ¬near (0,0) (1,-r) ∧ ¬near (1,0) (1,-r) := by
  simp only [near,ab]
  split_ifs <;> omega

-- The final-edge average cancels the incoming higher shell in the
-- projected first derivative. down, same, up denote A_(h,j) U_j.
theorem projection (m rest down same up : ℝ) :
    (rest - same - up) + (m*same + (up-down)/2) +
    (down+same+up)/2 = rest + (m-1/2)*same := by ring

theorem first_density (J τ E a : ℝ) (lo : E*(2*J*τ)≤a) :
    J*(4*E*τ) ≤ 2*a := by linarith

theorem norm_density (J τ E O a : ℝ) (overlap : O≤E)
    (lo : E*(2*J*τ)^2≤a) :
    J^2*(4*τ^2*(E+O)) ≤ 2*a := by
  have bound : 0 ≤ 4*J^2*τ^2*(E-O) := by
    have h : 0≤E-O := sub_nonneg.mpr overlap
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg J))
      (sq_nonneg τ)) h
  linarith

#print axioms survival_parity
#print axioms inward
#print axioms two_step
#print axioms bits
#print axioms block_length
#print axioms span
#print axioms closed_ball
#print axioms separated
#print axioms gaps
#print axioms projection
#print axioms first_density
#print axioms norm_density
end Tropical150
