import Marked175Contrast
open Gate165 Grid165 Coarse169 Finset Real Classical
open scoped BigOperators
noncomputable section
namespace Marked175
variable {m n p : ℕ}

def flipRows (u : Segment p → Bool) (q : State (Box m n p)) : State (Box m n p) :=
  fun v => xor (u v.1.2.2 && !v.2.1 && !v.2.2.2) (q v)

theorem flip_inv (u : Segment p → Bool) :
    Function.Involutive (flipRows (m:=m) (n:=n) u) := by
  intro q
  funext v
  unfold flipRows
  cases (u v.1.2.2 && !v.2.1 && !v.2.2.2) <;> cases q v <;> rfl

theorem flip_par (u : Segment p → Bool) (q : State (Box m n p)) (r : Segment p) :
    parity r (flipRows u q)=spin (u r)*parity r q := by
  simp [parity,edge,flipRows,root,advance,spin_xor,show spin false=1 from rfl]
  ring

def pattern (f : Segment p → Bool) (q : State (Box m n p)) : Prop :=
  ∀ r,parity r q=spin (f r)

theorem translate_pattern (f g : Segment p → Bool) (q : State (Box m n p)) :
    pattern f (flipRows (fun r => xor (f r) (g r)) q) ↔ pattern g q := by
  simp only [pattern,flip_par,spin_xor]
  apply forall_congr'
  intro r
  constructor
  · intro h
    calc
      _ = (spin (f r) * spin (g r)) * ((spin (f r) * spin (g r))*parity r q) := by
        rw [←mul_assoc,←sq,mul_pow,spin_sq,spin_sq,one_mul,one_mul]
      _ = _ := by rw [h,mul_right_comm,←sq,spin_sq,one_mul]
  · intro h
    rw [h,mul_assoc,←sq,spin_sq,mul_one]

def sector (m n : ℕ) (f : Segment p → Bool) :=
  (reps m n p).filter (fun s => pattern f (label s))

theorem count_fine (m n : ℕ) (f : Segment p → Bool) :
    2 * (∑ q : State (Box m n p), if pattern f q then (1:ℝ) else 0) =
    ((sector m n f).card : ℝ) * (Fintype.card (Gauge (Cells m n p)) : ℝ) := by
  have a := regroup A (B (torus m n p))
    (fun q => if pattern f q then (1:ℝ) else 0)
  rw [size_two,Nat.cast_ofNat] at a
  rw [a,sector,←nsmul_eq_mul,←sum_const,sum_filter]
  apply sum_congr rfl
  intro s _
  simp only [pattern,invariant,label,sum_const,card_univ,nsmul_eq_mul]
  split <;> simp_all only [mul_one,mul_zero,if_true,if_false]

theorem equal_sectors (m n : ℕ) (f g : Segment p → Bool) :
    (sector m n f).card=(sector m n g).card := by
  have z := count_fine m n f
  let e := Equiv.ofBijective _ (flip_inv (m:=m) (n:=n) (fun r => xor (f r) (g r))).bijective
  have z' : (∑ q : State (Box m n p), if pattern f q then (1:ℝ) else 0) =
      ∑ q : State (Box m n p), if pattern g q then (1:ℝ) else 0 := by
    rw [←Equiv.sum_comp e]
    exact sum_congr rfl (fun q _ => if_congr (translate_pattern f g q) rfl rfl)
  rw [z',count_fine] at z
  have hp : 0 < (Fintype.card (Gauge (Cells m n p)) : ℝ) := by
    have i : Nonempty (Gauge (Cells m n p)) := ⟨nilState _,nilState _⟩
    exact_mod_cast Fintype.card_pos
  exact_mod_cast (mul_right_cancel₀ hp.ne' z).symm

def bits (s : Labels m n p) : Segment p → Bool :=
  fun r => decide (parity r (label s) = -1)

theorem bits_spec (f : Segment p → Bool) (s : Labels m n p) :
    bits s=f ↔ pattern f (label s) := by
  rw [show bits s=f ↔ ∀ r,bits s r=f r from ⟨congrFun,funext⟩,pattern]
  apply forall_congr'
  intro r
  have or : parity r (label s)=1 ∨ parity r (label s) = -1 := by
    have j := parity_sq r (label s)
    have h : (parity r (label s)-1)*(parity r (label s)+1)=0 := by nlinarith
    rcases mul_eq_zero.mp h with t|t
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases or with j | j <;> cases f r <;> norm_num [bits,j,spin]

theorem all_profiles (m n : ℕ) (f : Segment p → Bool) :
    2^(p+1) * (sector m n f).card = 2^(6*((m+1)*(n+1)*(p+1))+1) := by
  have z := sum_fiberwise_of_maps_to
    (show ∀ s ∈ reps m n p, bits s ∈ (univ : Finset (Segment p → Bool)) from
      fun _ _ => mem_univ _) (fun _ => (1:ℕ))
  have y : (∑ g : Segment p → Bool,(sector m n g).card)=(reps m n p).card := by
    simpa [bits_spec,sector] using z
  rw [show (reps m n p).card=_ from count_box m n p] at y
  rw [←y]
  have h := sum_congr (show (univ : Finset (Segment p → Bool))=univ from rfl)
    (fun g _ => equal_sectors m n g f)
  rw [h]
  simp [Segment,Fintype.card_fun]

#print axioms all_profiles
#print axioms flip_par
#print axioms equal_sectors
end Marked175
