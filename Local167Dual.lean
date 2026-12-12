import Local167Scan
open Finset
open scoped BigOperators
namespace Local167

theorem terminal_adj (n : ℕ) (f g : Line) :
    pairing (n+1) (J (n+1) f) g = pairing (n+1) f (fun _ => g n) := by
  unfold pairing
  have e (i : ℕ) : J (n+1) f i * g i=if i=n then P f (n+1)*g n else 0 := by
    by_cases h : i=n <;> simp [J,h]
  simp only [e,←sum_mul]
  simp [P]

abbrev Sheet := ℕ → ℕ → B
def horizontal (f : Sheet) : Sheet := fun i j => P (fun k => f k j) i
def vertical (f : Sheet) : Sheet := fun i j => P (f i) j
def sheet_dot (m n : ℕ) (f g : Sheet) :=
    ∑ i ∈ range m, pairing n (f i) (g i)

theorem commute (f : Sheet) : horizontal (vertical f) = vertical (horizontal f) := by
  funext i j
  simp only [horizontal,vertical,P]
  rw [sum_comm]

theorem one_scan (m n : ℕ) (f g : Sheet) :
    sheet_dot m n (horizontal (vertical f)) g =
    sheet_dot m n (horizontal f) (fun i => Q n (g i)) := by
  rw [commute,sheet_dot,sheet_dot]
  exact sum_congr rfl (fun i _ => adjoint n (horizontal f i) (g i))

theorem telescoping (f : Line) (n : ℕ) :
    (∑ i ∈ range n, (f (i+1)-f i))=f n-f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    abel
#print axioms terminal_adj
#print axioms one_scan
#print axioms telescoping
end Local167
