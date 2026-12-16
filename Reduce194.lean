import Grade194
/-! Algebraic gates: a nonzero leading coefficient and any choice of one
root are sufficient. Clearing a common denominator does not require division
by a discriminant, and makes no simplicity assumption. -/
namespace Reduce194
open Grade194 Finset
open scoped BigOperators
noncomputable section
variable {F E : Type*} [Field F] [Field E] [Algebra F E]

structure Gate (A : Grade F E) (y : E) (D : ℕ) where
  e : ℕ
  pos : 0<e
  degree : e≤D
  a : E
  ne : a≠0
  ca : a ∈ A.atN D
  r : Fin e → E
  cr : ∀ j, r j ∈ A.atN D
  eq : a*y^e=∑ j, r j*y^j.val

variable {A : Grade F E} {y : E} {D : ℕ}

theorem reduce_power (g : Gate A y D) (n i : ℕ) (hi : i≤n) :
    g.a^n*y^i ∈ rows A y (D*n) g.e := by
  induction n generalizing i with
  | zero =>
    exact atom (powers g.ca 0) (lt_of_le_of_lt hi g.pos)
  | succ n ih =>
    rcases lt_or_ge i g.e with small|large
    · exact atom (powers g.ca (n+1)) small
    let k := i-g.e
    have expand :
        g.a^(n+1)*y^i=∑ j : Fin g.e, g.r j*(g.a^n*y^(k+j.val)) := by
      calc
        _ = g.a^n*y^k*(g.a*y^g.e) := by
          rw [pow_succ,show i=k+g.e from (Nat.sub_add_cancel large).symm,pow_add]
          ring
        _ = _ := by
          rw [g.eq,mul_sum]
          apply sum_congr rfl
          intro j _
          rw [pow_add]
          ring
    rw [expand,Nat.mul_succ,add_comm (D*n)]
    apply Submodule.sum_mem
    intro j _
    apply left_rows (g.cr j)
    apply ih
    dsimp [k]
    omega

theorem reduce_all (g : Gate A y D) (n : ℕ) {b : E} (hb : b ∈ (adjoin A y).atN n) :
    g.a^n*b ∈ rows A y ((D+1)*n) g.e := by
  change b ∈ rows A y n (n+1) at hb
  apply left_span hb
  rintro _ ⟨c,hc,i,hi,rfl⟩
  rw [mul_left_comm,add_mul,one_mul,add_comm (D*n)]
  exact left_rows hc (reduce_power g n i (Nat.le_of_lt_succ hi))

def rational (D : ℕ) (hD : 1≤D) (num den : E) (hn : num ∈ A.atN D)
    (hd : den ∈ A.atN D) (nz : den≠0) : Gate A (num/den) D where
  e := 1
  pos := Nat.one_pos
  degree := hD
  a := den
  ne := nz
  ca := hd
  r _ := num
  cr _ := hn
  eq := by simp; rw [mul_comm,div_mul_cancel₀ _ nz]

#print axioms reduce_power
#print axioms reduce_all
#print axioms rational
end
end Reduce194
