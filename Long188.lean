import Certificate188
import Frontier188
import Shift188

/-! Seven exact rows can be evaluated by positive initial data and a
finite-difference boundary. This file uses the r=6 row explicitly. -/
namespace Long188
open Certificate188 Transfer188 Rows188

theorem positive (f g : ℕ → ℤ) (k : ℕ)
    (init : block f 1 k = block g 1 k)
    (law : ∀ n, dif f k n = dif g k n) :
    ∀ n, f n=g n := by
  have pos : ∀ j, f (j+1) = g (j+1) := by
    apply unique (fun x => f (x+1)) (fun x => g (x+1)) k 0
    · intro j hj
      apply block_eq f g 1 k init <;> omega
    · intro j
      rw [Shift188.shift_dif,Shift188.shift_dif,law]
  have tail : ∀ j, 0<j → f j=g j := by
    rintro (_|j) h
    · omega
    · exact pos j
  intro n
  cases n with
  | zero =>
    have e := Frontier188.pulse f g k 0 (f 0-g 0) (by ring) tail
    rw [law] at e
    omega
  | succ n => exact pos n

def w : List ℤ := [-281416,1063960,11265790,85628710,461941960,1720514344,4422197376,7875756368,9685160840,8069018504,4349585760,1369624720,191452064]
def held : List ℤ := [196378907181496,392036909169144,754032591291728,1402547442196038,2531103733005856,4444029255448460]
def model12 (n : ℕ) : ℤ :=
  gen w n + if n=0 then 16984 else if n=1 then 1512 else if n=2 then 24 else 0

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem initial : block model12 1 14 = diag12 := by decide
theorem check : block model12 15 6 = held := by decide

def residual (n : ℕ) : ℤ :=
  if n=0 then -800 else if n=1 then 1200 else if n=2 then 24 else 0

theorem boundary (n : ℕ) : dif model12 13 n = residual n := by
  by_cases h : n<3
  · have z := run_block model12 n 13
    have t : run 13 (block model12 n 14) = [residual n] := by
      rcases (show n=0 ∨ n=1 ∨ n=2 by omega) with h|h|h <;> subst n <;> decide
    rw [t] at z
    exact (List.cons.inj z).1.symm
  · rw [window model12 (gen w) 13 n,gen_degree w 13 n (by decide)]
    · simp [residual,show n≠0 by omega,show n≠1 by omega,show n≠2 by omega]
    · intro j hj _
      simp [model12,show j≠0 by omega,show j≠1 by omega,show j≠2 by omega]

theorem recovery (f : ℕ → ℤ) (data : block f 1 13 = diag12.take 13)
    (law : ∀ n, dif f 13 n = residual n) :
    (∀ n, f n = model12 n) ∧ f 0 = -264432 := by
  have same : ∀ n, f n=model12 n := by
    apply positive f model12 13
    · rw [data]
      decide
    · intro n
      rw [law,boundary]
  exact ⟨same,(same 0).trans (by decide)⟩

/-- Second proof path. Here no band decomposition is used. -/
theorem forward (f : ℕ → ℤ)
    (input : block f 0 20 = -264432::(diag12 ++ held.take 5))
    (far : ∀ j, dif f 13 (j+7)=0) : ∀ n, f n=model12 n := by
  apply unique f model12 13 7
  · have e : block f 0 20=block model12 0 20 := input.trans (by decide)
    exact fun j h => block_eq _ _ 0 20 e j (by omega) h
  · intro j
    rw [add_comm 7 j,far,boundary]
    simp [residual]

#print axioms positive
#print axioms initial
#print axioms check
#print axioms boundary
#print axioms recovery
#print axioms forward
end Long188
