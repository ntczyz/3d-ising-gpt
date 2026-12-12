import Axis166Shift
import Gate165Sign
open Gate165
noncomputable section
namespace Gram170
open Axis166

-- Products at one body diagonal and at two copies of a face diagonal.
theorem opposite (a b c d : Bool) (h : spin a * spin b=spin c * spin d) :
    xor a c=xor b d := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [spin] at h ⊢

theorem adjacent (a b c d : Bool) (h : spin a + spin b=spin c + spin d) :
    xor a c=xor b d := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [spin] at h ⊢

theorem transport (a b c d p q r s : Bool)
    (h : spin a * spin b + spin c * spin d=spin p * spin q + spin r * spin s) :
    xor (xor a p) (xor b q)=xor (xor c r) (xor d s) := by
  have w (i j k l : Bool) :
      xor (xor i k) (xor j l) = xor (xor i j) (xor k l) := by
    cases i <;> cases j <;> cases k <;> cases l <;> rfl
  rw [w a b p q,w c d r s]
  apply adjacent
  have m (u v : Bool) : spin (xor u v)=spin u*spin v := by
    cases u <;> cases v <;> norm_num [spin]
  simp only [m,h]

variable {I J H : Type}
-- a,b,c are the relative changes on the three nonreference opposite pairs.
def coherent (a : J → H → B) (b : I → H → B) (c : I → J → B) :=
  (∀ i i' j k,b i k+c i j=b i' k+c i' j) ∧
  (∀ i j j' k,a j k+c i j=a j' k+c i j') ∧
  (∀ i j k k',a j k+b i k=a j k'+b i k')

theorem normal (a : J → H → B) (b : I → H → B) (c : I → J → B)
    (h : coherent a b c) (i₀ : I) (j₀ : J) (k₀ : H) (i : I) (j : J) (k : H) :
    a j k = a j k₀ + (a j₀ k-a j₀ k₀) ∧
    b i k = b i k₀ - (a j₀ k-a j₀ k₀) ∧
    c i j = c i₀ j₀ - (b i k₀-b i₀ k₀) - (a j k₀-a j₀ k₀) := by
  obtain ⟨x,y,z⟩ := h
  have t : b i k = b i k₀ - (a j₀ k-a j₀ k₀) := by
    have d := z i j₀ k k₀
    calc
      _ = (a j₀ k+b i k) - a j₀ k := by abel
      _ = _ := by rw [d]; abel
  refine ⟨?_,t,?_⟩
  · calc
      _ = (a j k + b i k) - b i k := by abel
      _ = _ := by rw [z i j k k₀,t]; abel
  · calc
      _ = (b i k₀+c i j)-b i k₀ := by abel
      _ = b i₀ k₀+((a j k₀+c i₀ j)-a j k₀)-b i k₀ := by rw [x i i₀ j k₀]; abel
      _ = _ := by rw [y i₀ j j₀ k₀]; abel

#print axioms opposite
#print axioms transport
#print axioms normal
end Gram170
