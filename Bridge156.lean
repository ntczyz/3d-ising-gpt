import Corner156
open Finset Tile148 Pauli149 Mirror150 Bridge155 Corner155 Corner156
open scoped BigOperators Matrix
noncomputable section
namespace Bridge156

abbrev Axis (n : ℕ) := Option (Bool × Fin n)
abbrev Field (X : Type*) (n : ℕ) := Axis n → Axis n → X
abbrev Patch (X : Type*) (n : ℕ) := Line (Line X n) n
variable {X : Type*} {n : ℕ}

def incoming (V : X → X → ℝ) (p : Axis n → X) : Axis n → ℝ
  | none => 1
  | some (b,i) => V (before (p none) (fun j => p (some (b,j))) i) (p (some (b,i)))

def lattice (D : X → ℝ) (V : X → X → ℝ) (p : Field X n) :=
  ∏ i, ∏ j, D (p i j) * incoming V (fun k => p k j) i * incoming V (p i) j

def join (c : X) (u l b r : Line X n) (a d e f : Patch X n) : Field X n
  | none,none => c
  | none,some (false,j) => u j
  | none,some (true,j) => b j
  | some (false,i),none => l i
  | some (true,i),none => r i
  | some (false,i),some (false,j) => a i j
  | some (true,i),some (false,j) => d i j
  | some (true,i),some (true,j) => e i j
  | some (false,i),some (true,j) => f i j

theorem axis_prod (f : Axis n → ℝ) :
    ∏ x, f x = f none * ((∏ i, f (some (false,i))) * ∏ i, f (some (true,i))) := by
  rw [Fintype.prod_option,Fintype.prod_prod_type,Fintype.prod_bool,mul_comm (∏ i, f (some (true,i)))]

theorem axis_pair_prod (g : Field ℝ n) :
    (∏ i, ∏ j,g i j) = g none none *
      (∏ j,g none (some (false,j))) * (∏ i,g (some (false,i)) none) *
      (∏ j,g none (some (true,j))) * (∏ i,g (some (true,i)) none) *
      (∏ i,∏ j,g (some (false,i)) (some (false,j))) *
      (∏ i,∏ j,g (some (true,i)) (some (false,j))) *
      (∏ i,∏ j,g (some (true,i)) (some (true,j))) *
      (∏ i,∏ j,g (some (false,i)) (some (true,j))) := by
  simp only [axis_prod,prod_mul_distrib]
  ring

theorem lattice_join (D : X → ℝ) (V : X → X → ℝ)
    (c : X) (u l b r : Line X n) (a d e f : Patch X n) :
    lattice D V (join c u l b r a d e f) =
      D c * wire D V c u * wire D V c l * wire D V c b * wire D V c r *
      grid D V u l a * grid D V u r d * grid D V b r e * grid D V b l f := by
  rw [lattice,axis_pair_prod]
  simp only [incoming,join,mul_one,wire,grid,before_swap]
  rfl

abbrev Parts (X : Type*) (n : ℕ) := X × Line X n × Line X n × Line X n × Line X n ×
  Patch X n × Patch X n × Patch X n × Patch X n

def parts (X : Type*) (n : ℕ) : Parts X n ≃ Field X n where
  toFun := fun ⟨c,u,l,b,r,a,d,e,f⟩ => join c u l b r a d e f
  invFun := fun p => (p none none,
    (fun j => p none (some (false,j))), (fun i => p (some (false,i)) none),
    (fun j => p none (some (true,j))), (fun i => p (some (true,i)) none),
    (fun i j => p (some (false,i)) (some (false,j))),
    (fun i j => p (some (true,i)) (some (false,j))),
    (fun i j => p (some (true,i)) (some (true,j))),
    (fun i j => p (some (false,i)) (some (true,j))))
  left_inv := by rintro ⟨c,u,l,b,r,a,d,e,f⟩; rfl
  right_inv := by
    intro p
    funext i j
    rcases i with _|⟨(_|_),i⟩ <;> rcases j with _|⟨(_|_),j⟩ <;> rfl

#print axioms lattice_join
#print axioms parts
end Bridge156
