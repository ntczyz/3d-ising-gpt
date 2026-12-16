import Height206
import Monom206

namespace Cubic206
noncomputable section

variable {K R : Type} [Field K] [Field R] [Algebra K R]
    {F : Type} [Field F] [Algebra F R]

theorem mul_ind {r : ℕ} {v : Fin r → R} (hv : LinearIndependent F v)
    {a : R} (ha : a ≠ 0) : LinearIndependent F (fun i => a * v i) := by
  let L : R →ₗ[F] R := {
    toFun := fun x => a*x
    map_add' := mul_add a
    map_smul' := fun c x => mul_smul_comm c a x }
  have hk : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x h
    exact (mul_eq_zero.mp (show a*x = 0 from h)).resolve_left ha
  exact hv.map' L hk

/-- The set of sizes of finite independent families in the actual span.
    The upper bound below ensures that its natural supremum is the dimension. -/
def sizes (F : Type) [Field F] [Algebra F R] (z : R) (g : ℕ → R) (m : ℕ) : Set ℕ :=
  {r | ∃ v : Fin r → R, LinearIndependent F v ∧ ∀ i, v i ∈ W F z g m}

def dim (F : Type) [Field F] [Algebra F R] (z : R) (g : ℕ → R) (m : ℕ) :=
  sSup (sizes F z g m)

theorem dyadic (m a : ℕ) (ha : 0 < a) :
    ∃ n, m < a*D n ∧ (n = 0 ∨ a*D n ≤ 2*m) := by
  have growth (k : ℕ) : k < D k := by
    induction k with
    | zero => decide
    | succ k ih => rw [twice]; omega
  have ex : ∃ n, m < a * D n :=
    ⟨m,(growth m).trans_le (by simpa using Nat.mul_le_mul_right (D m) ha)⟩
  refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
  cases e : Nat.find ex with
  | zero => exact Or.inl rfl
  | succ n =>
    have le := Nat.find_min ex (m := n) (by omega)
    right
    rw [twice,mul_left_comm]
    omega

namespace Link
variable {T : Tower K R} (L : Link T)

theorem upper_level (bin : ∀ c : F, c=0 ∨ c=1) {n m r : ℕ} (hm : m < 4*D n)
    (hr : r ∈ sizes F L.z L.g m) : r ≤ D n * (4*D n+5) * m + 1 := by
  obtain ⟨v,hv,hw⟩ := hr
  have hc (i) := L.common n m hm ((binary_words F _ _ bin).mp (hw i))
  have hn : T.delta ≠ 0 := mul_ne_zero T.y0 L.nz
  exact (T.P n).cap (mul_ind hv (pow_ne_zero m hn)) (fun i => (hc i).1)
    (fun i => (hc i).2)

theorem ceiling (bin : ∀ c : F, c=0 ∨ c=1) (m : ℕ) :
    (m+2)^3 ∈ upperBounds (sizes F L.z L.g m) := by
  obtain ⟨n,hm,hg⟩ := dyadic m 4 (by decide)
  intro r hr
  apply (L.upper_level bin hm hr).trans
  rcases hg with e|le
  · subst n
    rw [show D 0 = 1 by rfl]
    nlinarith [Nat.zero_le (m^3)]
  · have gd : 2 * D n ≤ m := by omega
    have h1 := Nat.mul_le_mul_right m (Nat.pow_le_pow_left gd 2)
    have h2 := Nat.mul_le_mul_right m gd
    nlinarith

theorem floor [Algebra F K] [IsScalarTower F K R] (bin : ∀ c : F, c=0 ∨ c=1)
    (ht : LinearIndependent F (fun j : ℕ => T.t^j))
    {n m : ℕ} (hm : 22500*D n ≤ m) :
    4*D n^3 ≤ dim F L.z L.g m := by
  obtain ⟨v,hv,h⟩ := L.lower bin ht n
  let e := (Fintype.equivFin (Tower.Grid n)).symm
  rw [←Tower.grid_card n]
  apply le_csSup (show BddAbove (sizes F L.z L.g m) from ⟨_,L.ceiling bin m⟩)
  exact ⟨v ∘ e,hv.comp e e.injective,fun i => (binary_words F L.z L.g bin).mpr
    (L.G.mono hm (h (e i)))⟩

/-- Sharp exponent, with explicit non-optimized constants, for every
    cutoff. The input tower and the physical Taylor identities are explicit. -/
theorem cubic [Algebra F K] [IsScalarTower F K R] (bin : ∀ c : F, c=0 ∨ c=1)
    (ht : LinearIndependent F (fun j : ℕ => T.t^j)) (m : ℕ) :
    dim F L.z L.g m ≤ (m+2)^3 ∧
      (22500 ≤ m → 4*m^3 < 45000^3 * dim F L.z L.g m) := by
  refine ⟨csSup_le' (L.ceiling bin m),?_⟩
  intro hm
  obtain ⟨n,hn,hg⟩ := dyadic m 22500 (by decide)
  cases n with
  | zero => rw [show D 0 = 1 by rfl] at hn; omega
  | succ n =>
    rw [twice] at hn hg
    have lf := L.floor bin ht (n := n) (m := m) (by omega)
    calc
      _ < 4*(45000*D n)^3 := Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_left (by omega) (by decide)) (by decide)
      _ = 45000^3*(4*D n^3) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ lf

#print axioms mul_ind
#print axioms dyadic
#print axioms upper_level
#print axioms ceiling
#print axioms floor
#print axioms cubic
end Link
end
end Cubic206
