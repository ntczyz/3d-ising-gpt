import Mathlib.RingTheory.PowerSeries.Basic
import Frontier188
import Mathlib.Tactic.Abel

/-! Formal activity t. The lower band may have arbitrary feedback
depending on t; its normalized one-step map only has to be I+tH(t).
The remainder already absorbs all higher bands at orders 2n+11 and up. -/
namespace Formal188
open Transfer188 Frontier188 PowerSeries

abbrev S := PowerSeries ℤ
noncomputable section
def t : S := X
def row (M : ℕ → S) (r n : ℕ) := coeff ℤ (2*r) (M n)

variable {V : Type*} [AddCommGroup V] [Module S V]

theorem lower_dif (F H : V →ₗ[S] V) (form : ∀ z, F z = z + t • H z)
    (v : V) (k n : ℕ) : ∃ w, dif (wave F v) k n = t^k • w := by
  induction k with
  | zero => exact ⟨wave F v n, by simp [dif]⟩
  | succ k ih =>
    obtain ⟨w,h⟩ := ih
    refine ⟨-(H w), ?_⟩
    rw [dif,advance,h,form, map_smul, ← mul_smul,pow_succ',smul_neg]
    abel

theorem degree (F H : V →ₗ[S] V) (form : ∀ z, F z = z + t • H z)
    (v : V) (l : V →ₗ[S] S) (r n : ℕ) :
    dif (row (fun i => l (wave F v i)) r) (2*r+1) n = 0 := by
  obtain ⟨w,h⟩ := lower_dif F H form v (2*r+1) n
  let read : V →+ ℤ := (coeff ℤ (2*r)).toAddMonoidHom.comp l.toAddMonoidHom
  rw [show row (fun i => l (wave F v i)) r =
        fun i => read (wave F v i) by rfl,dif_map,h]
  change coeff ℤ (2*r) (l (t^(2*r+1) • w)) = 0
  rw [map_smul,smul_eq_mul,t,coeff_X_pow_mul',if_neg (by omega)]

def extra (n : ℕ) (R : S) : S :=
  t^(2*n+8)*C ℤ 24 + t^(2*n+10)*C ℤ (q n) + t^(2*n+11)*R

theorem below (n r : ℕ) (R : S) (h : r ≤ n+3) :
    coeff ℤ (2*r) (extra n R) = 0 := by
  simp only [extra,t,map_add,coeff_X_pow_mul']
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  simp

theorem first (n : ℕ) (R : S) :
    coeff ℤ (2*(n+4)) (extra n R) = 24 := by
  simp only [extra,t,map_add,coeff_X_pow_mul']
  rw [if_pos (by omega),if_neg (by omega),if_neg (by omega),
      show 2*(n+4)-(2*n+8)=0 by omega,coeff_zero_C,add_zero,add_zero]

theorem second (n : ℕ) (R : S) :
    coeff ℤ (2*(n+5)) (extra n R) = q n := by
  simp only [extra,t,map_add,coeff_X_pow_mul']
  rw [if_pos (by omega),if_pos (by omega),if_neg (by omega),
      show 2*(n+5)-(2*n+8)=2 by omega,show 2*(n+5)-(2*n+10)=0 by omega,
      coeff_zero_C,coeff_ne_zero_C (by decide : 2≠0),zero_add,add_zero]

theorem identify (F H : V →ₗ[S] V) (form : ∀ z, F z = z + t • H z)
    (v : V) (l : V →ₗ[S] S) (M R : ℕ → S)
    (split : ∀ n, M n = l (wave F v n) + extra n (R n)) :
    FirstTwo (row M) (row (fun i => l (wave F v i))) := by
  constructor
  · intro r n h
    unfold row
    rw [split,map_add,below n r _ h,add_zero]
  · intro n
    unfold row
    rw [split,map_add,first]
  · intro n
    unfold row
    rw [split,map_add,second]
  · exact degree F H form v l

theorem laws (F H : V →ₗ[S] V) (form : ∀ z, F z = z + t • H z)
    (v : V) (l : V →ₗ[S] S) (M R : ℕ → S)
    (split : ∀ n, M n = l (wave F v n) + extra n (R n)) (n : ℕ) :
    dif (row M (n+4)) (2*n+9) n = 24 ∧
    dif (row M (n+5)) (2*n+11) n = 168*(n:ℤ)^2+520*n+512 :=
  frontier _ _ (identify F H form v l M R split) n

#print axioms lower_dif
#print axioms degree
#print axioms below
#print axioms first
#print axioms second
#print axioms identify
#print axioms laws
end
end Formal188
