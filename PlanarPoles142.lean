import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

namespace PlanarPoles142
open PowerSeries
noncomputable section

/-- Clear the indicated power of the only prospective finite pole. -/
def Clears (d : ℕ) (f : ℕ → ℤ) : Prop :=
  ∃ p : Polynomial ℤ, (1-X)^d * mk f = (p : PowerSeries ℤ)

theorem one_step (f : ℕ → ℤ) :
    (1-X)*mk f = C ℤ (f 0) + X*mk (fun n => f (n+1)-f n) := by
  ext n
  rw [sub_mul, one_mul, map_sub, map_add]
  cases n with
  | zero => simp
  | succ n => simp only [coeff_succ_C, coeff_succ_X_mul, coeff_mk, zero_add]

theorem antidifference {f g : ℕ → ℤ} {d : ℕ}
    (h : ∀ n, f (n+1)-f n=g n) (hg : Clears d g) : Clears (d+1) f := by
  obtain ⟨p,hp⟩ := hg
  refine ⟨(1-Polynomial.X)^d * Polynomial.C (f 0)+Polynomial.X*p, ?_⟩
  have hf := one_step f
  rw [show (fun n => f (n+1)-f n)=g from funext h] at hf
  rw [pow_succ, mul_assoc, hf, mul_add, mul_left_comm _ X, hp]
  have hs : ((1-Polynomial.X : Polynomial ℤ) : PowerSeries ℤ) = 1-X := by
    exact (Polynomial.coeToPowerSeries.ringHom (R := ℤ)).map_sub 1 Polynomial.X |>.trans
      (by simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_one, Polynomial.coe_X])
  simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, hs,
    Polynomial.coe_C, Polynomial.coe_X]

theorem add {f g : ℕ → ℤ} {d : ℕ} (hf : Clears d f) (hg : Clears d g) :
    Clears d (fun n => f n+g n) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  refine ⟨p+q,?_⟩
  have h : mk (fun n => f n+g n) = mk f + mk g := by ext n; simp
  rw [h, mul_add, hp, hq, Polynomial.coe_add]

def B (a s n : ℕ) : ℤ := (n+s).choose a

@[simp] theorem base (s n : ℕ) : B 0 s n=1 := by simp [B]

theorem pascal (a s n : ℕ) : B (a+1) s (n+1)=B (a+1) s n+B a s n := by
  simp only [B, show n+1+s=(n+s)+1 by omega, Nat.choose_succ_succ, Nat.cast_add]
  ring

/-- Arbitrary Fourier shifts and both binomial degrees are retained. -/
theorem product (a b : ℕ) : ∀ s r : ℕ,
    Clears (a+b+1) (fun n => B a s n * B b r n) := by
  induction a generalizing b with
  | zero =>
    intro s r
    induction b with
    | zero =>
      apply antidifference (g := fun _ => 0)
      · simp
      · refine ⟨0, ?_⟩
        simp
        ext n
        simp
    | succ b ih =>
      apply antidifference (g := fun n => B 0 s n * B b r n)
      · intro n
        rw [pascal]
        simp
      · exact ih
  | succ a ih =>
    induction b with
    | zero =>
      intro s r
      apply antidifference (g := fun n => B a s n * B 0 r n)
      · intro n
        rw [pascal]
        simp
      · exact ih 0 s r
    | succ b jh =>
      intro s r
      let g := fun n => B a s n * B (b+1) (r+1) n
      let h := fun n => B (a+1) s n * B b r n
      apply antidifference (g := fun n => g n+h n)
      · intro n
        have shift : B (b+1) (r+1) n=B (b+1) r (n+1) := by
          simp only [B, show n+(r+1)=n+1+r by omega]
        dsimp [g,h]
        rw [shift, pascal a, pascal b]
        ring
      · apply add
        · simpa only [Nat.succ_add, Nat.add_succ] using ih (b+1) s (r+1)
        · exact jh s r

/-- Fourier exponent zero pairs the holomorphic index i with i+k on
the opposite factor. Finite cutoffs avoid any summability assumption. -/
theorem constant_pair {R : Type*} [CommSemiring R] (v : R)
    (A B' : ℕ → R) (k N : ℕ) :
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N+k),
      if i+k=j then A i * B' j * v^(i+j) else 0) =
      v^k * ∑ i ∈ Finset.range N, A i * B' (i+k) * (v^2)^i := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hij : i+k ∈ Finset.range (N+k) :=
    Finset.mem_range.mpr (Nat.add_lt_add_right (Finset.mem_range.mp hi) k)
  simp only [Finset.sum_ite_eq, hij, if_true]
  rw [show i+(i+k)=k+2*i by omega, pow_add, pow_mul]
  ring

/-- The actual binomial factors arising from denominators of positive
powers p+1 and q+1, after taking a Fourier coefficient of order k. -/
theorem shifted_fourier (p q k : ℕ) :
    Clears (p+q+1) (fun n =>
      ((n+p).choose p : ℤ) * ((n+k+q).choose q : ℤ)) := by
  simpa only [B, Nat.add_assoc] using product p q p (k+q)

#print axioms constant_pair
#print axioms shifted_fourier
end
end PlanarPoles142
