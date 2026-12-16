import Residues206
import Cost206

namespace Cubic206
open scoped BigOperators
noncomputable section

def D (n : ℕ) : ℕ := 2^n
theorem pos (n : ℕ) : 0 < D n := by unfold D; positivity
theorem twice (n : ℕ) : D (n+1) = 2*D n := by unfold D; rw [pow_succ,mul_comm]
theorem eight (n : ℕ) : D (n+3) = 8*D n := by
  rw [twice,twice,twice]
  ring

/-- Inputs at the dyadic levels of the characteristic-two derivative
    tower. P n counts integral poles (normalized orders multiplied by D n).
    K is the rational function field, R can be the union of the levels.
    The bound and peak fields are D.24 applied to r_D and D.25 respectively.
    No estimate on a dimension or on a spanning weight is assumed. -/
structure Tower (K R : Type) [Field K] [Field R] [Algebra K R] where
  P : ℕ → Place R
  t : K
  S : ℕ → R
  char2 : ∀ x : R, x+x = 0
  y0 : algebraMap K R t ≠ 0
  yA : ∀ n, algebraMap K R t ∈ (P n).A
  yp : ∀ n, (P n).p (algebraMap K R t) = D n
  inc : ∀ n, (P n).A ≤ (P (n+1)).A
  scale : ∀ n, ∀ x ∈ (P n).A, (P (n+1)).p x = 2 * (P n).p x
  reg : ∀ n j, j < D n → S j ∈ (P n).A
  ind : ∀ n, LinearIndependent K (fun i : Fin (D n) => S i.val)
  bound : ∀ n j, j < D n → (P n).p (S j) ≤ D n * ((4*D n+3)*j)
  peak : ∀ n, 4 ≤ D n → ∃ j < D (n+3),
      D (n+3) * ((4*D n+3)*j) < (P (n+3)).p (S j)
  sig : ℕ → R →+* R
  sigA : ∀ n, ∀ x ∈ (P (n+1)).A, sig n x ∈ (P (n+1)).A
  sigP : ∀ n, ∀ x ∈ (P (n+1)).A, (P (n+1)).p (sig n x) = (P (n+1)).p x
  invol : ∀ n, ∀ x ∈ (P (n+1)).A, sig n (sig n x) = x
  fixed : ∀ n, ∀ x ∈ (P (n+1)).A, sig n x = x → x ∈ (P n).A
  shift : ∀ n, sig n (S (D n)) = S (D n) + 1

variable {K R : Type} [Field K] [Field R] [Algebra K R]
namespace Tower
variable (T : Tower K R)

def y := algebraMap K R T.t

/-- S_j = [y(1+y)]^j a_j(U), of cost at most 3j. -/
structure Fits (C : Cost R) : Prop where
  coord : T.y ∈ C.W 1
  jets : ∀ j, T.S j ∈ C.W (3*j)

theorem small (n j : ℕ) (h : j < D n) : (T.P n).p (T.S j) ≤ 4*(D n)^3 := by
  apply (T.bound n j h).trans
  have he := Nat.mul_le_mul_left (D n * (4*D n+3)) h
  change _ * (j+1) ≤ _ at he
  nlinarith [show 0 ≤ (D n)^2 by omega]

theorem realize (n : ℕ) : ∀ m ≥ 4*(D n)^3,
    ∃ x ∈ (T.P n).A, x ≠ 0 ∧ (T.P n).p x = m :=
  (T.P n).exact_pole (pos n) T.t (T.yA n) T.y0 (T.yp n) (T.ind n)
    (fun i => T.reg n i i.isLt) (fun i => T.small n i i.isLt)

theorem scale3 (n : ℕ) (x : R) (hx : x ∈ (T.P n).A) :
    (T.P (n+3)).p x = 8*(T.P n).p x := by
  rw [T.scale (n+2) x (T.inc _ (T.inc _ hx)), T.scale (n+1) x (T.inc _ hx),
    T.scale n x hx]
  ring

theorem peak_index (n : ℕ) (h : 4 ≤ D n) :
    ∃ j < D (n+3), D (n+3)^2 * (3*j) ≤ 48 * (T.P (n+3)).p (T.S j) ∧
      0 < (T.P (n+3)).p (T.S j) := by
  obtain ⟨j,hj,g⟩ := T.peak n h
  have ge : D n ≤ j := by
    by_contra! lt
    rw [T.scale3 n _ (T.reg n j lt),eight] at g
    nlinarith [T.bound n j lt]
  refine ⟨j,hj,?_,lt_of_le_of_lt (Nat.zero_le _) g⟩
  rw [eight] at g ⊢
  nlinarith [Nat.zero_le ((D n)^2*j)]

theorem cheap (C : Cost R) (f : T.Fits C) (n : ℕ) :
    ∃ z ∈ (T.P n).A, ∃ w, z ≠ 0 ∧ z ∈ C.W w ∧ 0 < (T.P n).p z ∧
      (T.P n).p z ≤ 4*D n^3 ∧ D n^2*w ≤ 48*(T.P n).p z := by
  by_cases lo : n < 5
  · have hd : D n ≤ 16 := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show n ≤ 4 by omega)
    have hd' := pos n
    refine ⟨_,T.yA n,1,T.y0,f.coord,?_⟩
    rw [T.yp]
    have h1 := Nat.mul_le_mul_left (D n) hd'
    have h2 := Nat.mul_le_mul_left (D n) h1
    refine ⟨hd',?_,?_⟩
    · nlinarith
    · nlinarith [Nat.mul_le_mul_left (D n) hd]
  · obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3,by omega⟩
    have hh : 4 ≤ D k := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 2 ≤ k by omega)
    obtain ⟨j,hj,g,hp⟩ := T.peak_index k hh
    exact ⟨_,T.reg _ j hj,3*j,(T.ind (k+3)).ne_zero (⟨j,hj⟩ : Fin (D (k+3))),f.jets j,hp,T.small _ _ hj,g⟩

#print axioms small
#print axioms realize
#print axioms scale3
#print axioms peak_index
#print axioms cheap
end Tower
end
end Cubic206
