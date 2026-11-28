import PhysicalSupport131

namespace BrickTable131
open Sparse57 (Point)
open CubicSupport131 PhysicalSupport131 Linked131 PowerSeries
open scoped BigOperators

def hist (s : Finset Point) (k : ℕ) : ℤ :=
  ∑ t∈s.powerset, if k=per t then 1 else 0

theorem hist_eq (s : Finset Point) (k : ℕ) :
    (hist s k:ℝ)=zeta (atom per k) s := by
  simp only [hist,zeta,atom,Int.cast_sum,Int.cast_ite,Int.cast_one,Int.cast_zero]

/-- A finite exact certificate for the coefficient division, using only integers. -/
def Valid (s : Finset Point) (d : ℕ → ℤ) (k : ℕ) : Prop :=
  d k = 2*k*hist s k - ∑ i : Fin k, hist s (k-i.val) * d i.val

instance (s : Finset Point) (d : ℕ → ℤ) (k : ℕ) : Decidable (Valid s d k) :=
  inferInstanceAs (Decidable (_ = (_ : ℤ)))

theorem certify (s : Finset Point) (d : ℕ → ℤ) (n : ℕ)
    (valid : ∀ k≤n,Valid s d k) (k : ℕ) (hk : k≤n) :
    coeff ℝ k (F per s)=(d k:ℝ) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [energy_coefficient (show s⊆s from Finset.Subset.rfl) k]
    change zeta (phi per s k) s=_
    rw [eval_phi per s s Finset.Subset.rfl k,←hist_eq]
    have rec := congrArg (Int.cast (R:=ℝ)) (valid k hk)
    change (d k:ℝ)=((_ : ℤ):ℝ) at rec
    push_cast at rec
    rw [rec]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [←hist_eq,←extraction per s s Finset.Subset.rfl (fun a _ => ground a) i.val,
      ih i.val i.isLt (by omega)]

def bondCount (a b c : ℕ) : ℕ := (a-1)*b*c+a*(b-1)*c+a*b*(c-1)

def pathCount (a b c : ℕ) : ℕ :=
  (a-2)*b*c+a*(b-2)*c+a*b*(c-2)
    +4*((a-1)*(b-1)*c+(a-1)*b*(c-1)+a*(b-1)*(c-1))

def row (a b c : ℕ) : ℕ → ℤ
  | 6 => 12*(a*b*c:ℕ)
  | 10 => 20*(bondCount a b c:ℤ)
  | 12 => -12*(a*b*c:ℕ)-24*(bondCount a b c:ℤ)
  | 14 => 28*(pathCount a b c:ℤ)
  | _ => 0

def box (a b c : ℕ) := region (a+1) (b+1) (c+1)

def Test (a b c : Nat) := ∀ k : Fin 15, Valid (box a b c) (row a b c) k.val
instance (a b c : Nat) : Decidable (Test a b c) :=
  inferInstanceAs (Decidable (∀ k : Fin 15, Valid _ _ k.val))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1200000 in
theorem small_table : ∀ a b c : Fin 3, a.val+b.val+c.val≤2 →
    Test (a.val+1) (b.val+1) (c.val+1) := by decide

theorem brick_coeff (a b c k : ℕ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (size : a+b+c≤5) (hk : k≤14) :
    coeff ℝ k (F per (box a b c))=(row a b c k:ℝ) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b≠0)
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c≠0)
  have valid := small_table ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ (by simp; omega)
  apply certify _ _ 14 _ k hk
  intro j hj
  exact valid ⟨j,by omega⟩

theorem cube_table : Test 2 2 2 := by native_decide

theorem cube_coeff (k : ℕ) (hk : k≤14) :
    coeff ℝ k (F per (box 2 2 2))=(row 2 2 2 k:ℝ) :=
  certify _ _ 14 (fun i hi => cube_table ⟨i,by omega⟩) k hk

end BrickTable131
