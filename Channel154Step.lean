import Channel154
open Mirror150 Finset
open scoped Matrix BigOperators
noncomputable section
namespace Channel154
variable {X J : Type*} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]

def splitWords (n : ℕ) : X × (Fin n → X) ≃ (Fin (n+1) → X) where
  toFun p := Fin.cons p.1 p.2
  invFun w := (w 0,Fin.tail w)
  left_inv p := by simp
  right_inv w := by simp

theorem sum_cons (n : ℕ) (f : (Fin (n+1) → X) → Sq J) :
    (∑ w,f w) = ∑ i, ∑ w, f (Fin.cons i w) := by
  rw [←Equiv.sum_comp (splitWords n) f,Fintype.sum_prod_type]
  rfl

def poly (A : X → Sq J) (c : List X → ℝ) (n : ℕ) :=
  ∑ w : Fin n → X, c (List.ofFn w) • word A n w

def shift (c : List X → ℝ) (i : X) : List X → ℝ := fun l => c (i::l)

theorem poly_step (A : X → Sq J) (c : List X → ℝ) (n : ℕ) :
    poly A c (n+1) = ∑ i,A i * poly A (shift c i) n := by
  rw [poly,sum_cons]
  simp only [word,Fin.cons_zero,Fin.tail_cons,List.ofFn_succ,Fin.cons_succ,poly,
    shift,Finset.mul_sum,Matrix.mul_smul]

def walk (W : Sq X) (A : X → Sq J) (B : X → Sq J) : ℕ → X → Sq J
  | 0, i => B i
  | n+1, i => ∑ j, W i j • (A j * walk W A B n j)

def trial (W : Sq X) (A : X → Sq J) (o : X) (c : List X → ℝ) (B : X → Sq J) (n : ℕ) :=
  ∑ d ∈ range n, poly A c (d+1) * walk W A B (n-1-d) o

theorem trial_step (W : Sq X) (A : X → Sq J) (o : X) (c : List X → ℝ)
    (B : X → Sq J) (n : ℕ) :
    trial W A o c B (n+1) =
      ∑ j,A j * (c [j] • walk W A B n o + trial W A o (shift c j) B n) := by
  rw [trial,sum_range_succ',add_comm]
  simp only [Nat.add_sub_cancel,Nat.sub_zero,poly_step A c,Finset.sum_mul,
    mul_assoc,trial,mul_add,sum_add_distrib,Finset.mul_sum]
  congr 1
  · apply sum_congr rfl
    intro i _
    simp [poly,word,shift]
  · rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [show n-(j+1)=n-1-j by omega]

#print axioms poly_step
#print axioms trial_step
end Channel154

