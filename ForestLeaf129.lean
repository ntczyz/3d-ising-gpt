import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace ForestLeaf129
def Config : Nat → Type
| 0 => Unit
| n+1 => Bool × Config n
def atSite : (n : Nat) → Fin n → Config n → Bool
| 0,i => Fin.elim0 i
| n+1,i => Fin.cases (fun s => s.1) (fun j s => atSite n j s.2) i
inductive Forest : Nat → Type
| empty : Forest 0
| root {n} (p : Forest n) : Forest (n+1)
| child {n} (p : Forest n) (parent : Fin n) : Forest (n+1)

def encode : {n : Nat} → Forest n → Config n → Config n
| _,.empty,s => s
| _,.root p,(b,s) => (b,encode p s)
| _,.child p i,(b,s) => (Bool.xor b (atSite _ i s),encode p s)
def decode : {n : Nat} → Forest n → Config n → Config n
| _,.empty,s => s
| _,.root p,(b,s) => (b,decode p s)
| _,.child p i,(b,s) => let x:=decode p s; (Bool.xor b (atSite _ i x),x)

theorem decode_encode {n} (p : Forest n) (s : Config n) : decode p (encode p s)=s := by
  induction p with
  | empty => rfl
  | root p ih => obtain ⟨b,s⟩ := s; simp [encode,decode,ih]
  | child p i ih => obtain ⟨b,s⟩ := s; simp [encode,decode,ih]
theorem encode_decode {n} (p : Forest n) (s : Config n) : encode p (decode p s)=s := by
  induction p with
  | empty => rfl
  | root p ih => obtain ⟨b,s⟩ := s; simp [encode,decode,ih]
  | child p i ih => obtain ⟨b,s⟩ := s; simp [encode,decode,ih]

def forestRoots : {n : Nat} → Forest n → Nat
| _,.empty => 0
| _,.root p => forestRoots p+1
| _,.child p _ => forestRoots p
def forestEdges : {n : Nat} → Forest n → Nat
| _,.empty => 0
| _,.root p => forestEdges p
| _,.child p _ => forestEdges p+1
def errors : {n : Nat} → Forest n → Config n → Nat
| _,.empty,_ => 0
| _,.root p,(_,s) => errors p s
| _,.child p i,(b,s) => errors p s + if b=atSite _ i s then 0 else 1

def spinSum : (n : Nat) → (Config n → ℝ) → ℝ
| 0,f => f ()
| n+1,f => spinSum n (fun s => f (false,s)+f (true,s))

theorem sum_scale (n) (f : Config n → ℝ) (c : ℝ) :
    spinSum n (fun s => c*f s)=c*spinSum n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [spinSum,←mul_add,ih]

theorem sum_forest {n} (p : Forest n) (q : ℝ) :
    spinSum n (fun s => q^errors p s)=2^(forestRoots p)*(1+q)^(forestEdges p) := by
  induction p with
  | empty => simp [spinSum,errors,forestEdges,forestRoots]
  | @root n p ih =>
    simp only [spinSum,errors,forestRoots,forestEdges]
    simp_rw [←two_mul,sum_scale,ih,pow_succ]
    ring
  | @child n p i ih =>
    simp only [spinSum,errors,forestRoots,forestEdges]
    have h (s : Config n) :
      q^(errors p s+if false=atSite _ i s then 0 else 1)+
      q^(errors p s+if true=atSite _ i s then 0 else 1) = (1+q)*q^(errors p s) := by
      cases b : atSite _ i s <;> simp [b,pow_succ] <;> ring
    simp_rw [h,sum_scale,ih,pow_succ]
    ring

theorem sum_mono (n) (f g : Config n → ℝ) (h : ∀ s,f s ≤ g s) : spinSum n f ≤ spinSum n g := by
  induction n with
  | zero => exact h _
  | succ n ih => exact ih _ _ (fun _ => add_le_add (h _) (h _))

theorem upper {n} (p : Forest n) (q : ℝ) (hq : 0≤q) (h1 : q≤1)
    (allErrors : Config n → Nat) (included : ∀ s, errors p s≤allErrors s) :
    spinSum n (fun s => q^allErrors s) ≤ 2^(forestRoots p)*(1+q)^(forestEdges p) := by
  rw [←sum_forest]
  apply sum_mono
  intro s
  exact pow_le_pow_of_le_one hq h1 (included s)
theorem lower {n} (p : Forest n) (q : ℝ) (hq : 0≤q)
    (allErrors : Config n → Nat) (spans : ∀ s,errors p s=0 → allErrors s=0) :
    2^(forestRoots p) ≤ spinSum n (fun s => q^allErrors s) := by
  have estimate : spinSum n (fun s => (0:ℝ)^errors p s) ≤ spinSum n (fun s => q^allErrors s) := by
    apply sum_mono
    intro s
    by_cases h : errors p s=0
    · simp [h,spans s h]
    · simpa [zero_pow h] using pow_nonneg hq (allErrors s)
  simpa [sum_forest] using estimate

theorem edge_count {n} (p : Forest n) : forestRoots p + forestEdges p=n := by
  induction p with
  | empty => rfl
  | root p ih => simp only [forestRoots,forestEdges]; omega
  | child p i ih => simp only [forestRoots,forestEdges]; omega
end ForestLeaf129


