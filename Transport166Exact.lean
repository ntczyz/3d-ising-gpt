import Transport166Triangle
open Gate165 Finset Classical
open scoped BigOperators
noncomputable section
namespace Transport166

theorem wrong (t : ℝ) (x : State Port) (h : sign low x=sign high x) :
    extension (-(sign low x)) t x = joined true t x := by
  have w : sign low (jump 4 7 x) = sign low x := by
    rw [jump_sign,if_neg (by decide),if_neg (by decide)]
  change _=bond 4 7 (-t) (bond 0 3 (-t) (cut t)) x
  symm
  rw [finish_one _ x (s:=sign low x) h.symm,extension,gate,gate]
  simp only [change]
  rw [finish_one (a:=0) (b:=3) (t:=-t) (cut t) x (s:=sign low x) rfl,
    finish_one (a:=0) (b:=3) (t:=-t) (cut t) (jump 4 7 x) (s:=sign low x) w]
  simp [mul_neg,neg_mul]

variable {I : Type} [Fintype I] [DecidableEq I]

def extProduct (t : ℝ) (z : I → State Port) (s : Finset I) :=
  ∏ i, extension (if i∈s then -1 else 1) t (z i)

theorem entry (t : ℝ) (z : Finset I → I → State Port) (q s : Finset I)
    (h : ∀ i,sign low (z q i)=sign high (z q i))
    (e : ∀ i,sign low (z q i)=if i∈q then -1 else 1) :
    extProduct t (z q) s=row t z q s := by
  refine prod_congr rfl (fun i _ => ?_)
  have g := Gate165.choose t (z q i) (h i)
  have k := wrong t (z q i) (h i)
  rw [e i] at g k
  by_cases a : i∈q <;> by_cases b : i∈s <;> simp [a,b] at g k ⊢ <;> simp [g,k]

theorem extension_free (t : ℝ) (C : Finset (Finset I)) (z : Finset I → I → State Port)
    (balanced : ∀ q∈C, ∀ i,sign low (z q i)=sign high (z q i))
    (flag : ∀ q∈C, ∀ i,sign low (z q i)=if i∈q then -1 else 1)
    (h : ∀ q∈C, ∀ i, i∉q → ∃ d, z q i ∘ perm d=z q i ∧ z q i (pin d)≠z q i (other d))
    (p : ∀ q∈C, ∀ i, Gate165.cube t (z q i)≠0)
    (c : Finset I → ℝ) (e : ∀ q∈C, ∑ s∈C, c s*extProduct t (z q) s=0) :
    ∀ q∈C,c q=0 := by
  apply independent t C z h p c
  intro q k
  have w := e q k
  simp_rw [fun s => entry t z q s (balanced q k) (flag q k)] at w
  exact w

#print axioms wrong
#print axioms entry
#print axioms extension_free
end Transport166
