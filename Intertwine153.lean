import PrefixBracket152
open Finset Mirror150 Tile148 Return150 Restart151
open Pauli149 (Mat plus T)
open scoped Matrix BigOperators
noncomputable section
namespace Disjoint153
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def lift (h : Config J → ℝ) (v : Config I → ℝ) (x : Config (I⊕J)) :=
  v (x ∘ Sum.inl) * h (x ∘ Sum.inr)

def Inter (h : Config J → ℝ) (X : Mat (I⊕J)) (A : Mat I) : Prop :=
  ∀ v : Config I → ℝ, X *ᵥ lift h v = lift h (A *ᵥ v)

variable {X Y : Mat (I⊕J)} {A B : Mat I} {h : Config J → ℝ}
theorem Inter.mul (x : Inter h X A) (y : Inter h Y B) : Inter h (X*Y) (A*B) := by
  intro v
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,y,x]

theorem Inter.add (x : Inter h X A) (y : Inter h Y B) : Inter h (X+Y) (A+B) := by
  intro v
  rw [Matrix.add_mulVec,Matrix.add_mulVec,x,y]
  funext i
  simp only [lift,Pi.add_apply,add_mul]

theorem Inter.zero : Inter h (0 : Mat (I⊕J)) 0 := by
  intro v
  rw [Matrix.zero_mulVec,Matrix.zero_mulVec]
  funext i
  exact (zero_mul _).symm

theorem gate_value {U : Type*} [Fintype U] [DecidableEq U] (q : U → Bool) (v : U → ℝ) (i : U) :
      (gate q *ᵥ v) i = (if q i then 1 else 0)*v i := by
    simp [gate,Matrix.mulVec,Matrix.dotProduct,Matrix.diagonal_apply,ite_mul]

theorem pair_gate (h : Config J → ℝ) (p : Config I → Bool) :
    Inter h (gate (fun x => p (x ∘ Sum.inl))) (gate p) := by
  intro v
  funext i
  rw [gate_value,lift,lift,gate_value,mul_assoc]

theorem Inter.visit_all (x : Inter h X A) (p : Config I → Bool) (R : ℕ) :
    Inter h (visit X (fun i => p (i ∘ Sum.inl)) R) (visit A p R) := by
  induction R with
  | zero =>
    simp only [visit,range_zero,sum_empty]
    exact Inter.zero
  | succ R ih =>
    rw [step,step]
    exact (x.mul (pair_gate h p)).add ((x.mul (pair_gate h (off p))).mul ih)

theorem Inter.cut_left (x : Inter h X A) (i : I) (R : ℕ) :
    Inter h (cut X (pin (Sum.inl i)) R) (cut A (pin i) R) :=
  (pair_gate h (pin i)).mul (x.visit_all (pin i) R)

theorem Inter.chain (x : Inter h X A) (l : List I) (R : ℕ) :
    Inter h (process R X (l.map Sum.inl)) (process R A l) := by
  induction l generalizing X A with
  | nil => exact x
  | cons i _ ih => exact ih (x.cut_left i R)

theorem split_sum (f : Config I → Config J → ℝ) :
    ∑ x : Config (I⊕J), f (x ∘ Sum.inl) (x ∘ Sum.inr) =
      ∑ i : Config I, ∑ j : Config J, f i j := by
  have e := Equiv.sum_comp (Equiv.sumArrowEquivProdArrow I J Bool)
    (fun x => f x.1 x.2)
  rw [Fintype.sum_prod_type] at e
  exact e

theorem start {M : Mat J} {α : ℝ} (ha : 0<α)
    (ev : M *ᵥ h = α • h)
    (tensor : ∀ x y, X x y = A (x ∘ Sum.inl) (y ∘ Sum.inl) * M (x ∘ Sum.inr) (y ∘ Sum.inr))
    (z : ℝ) : Inter h ((z/α) • X) (z • A) := by
  intro v
  funext i
  let a := i ∘ Sum.inl
  let b := i ∘ Sum.inr
  have eb : ∑ j,M b j*h j=α*h b := congrFun ev b
  simp only [Matrix.mulVec,Matrix.dotProduct,Matrix.smul_apply,smul_eq_mul,lift,tensor]
  rw [split_sum (fun u w => z/α*(A a u*M b w)*(v u*h w)),sum_mul]
  apply sum_congr rfl
  intro j _
  have k : ∀ y, z/α*(A a j*M b y)*(v j*h y) =
      (z/α*A a j*v j)*(M b y*h y) := by intro y; ring
  simp only [k,←mul_sum,eb]
  change _ = z * A a j * v j * h b
  field_simp
  ring

theorem lift_root (l : List I) (R : ℕ) {α z : ℝ}
    (ha : 0<α) (ph : ∀ x, 0<h x)
    (act : Inter h ((z/α) • X) (z • A))
    (root : PrefixRoot152.Root R l A z) :
    PrefixRoot152.Root R (l.map Sum.inl) X (z/α) := by
  obtain ⟨zp,v,nv,vp,ev⟩ := root
  refine ⟨div_pos zp ha,lift h v,fun i => mul_nonneg (nv _) (ph _).le,
    mul_pos vp (ph plus),?_⟩
  rw [act.chain l R v,ev]

#print axioms Inter.chain
#print axioms start
#print axioms lift_root
end Disjoint153
