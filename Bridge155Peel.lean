import Bridge155Push
open scoped Matrix BigOperators
open Finset Mirror150
noncomputable section
namespace Bridge155
variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
variable (D : X → ℝ) (V : X → X → ℝ)

def snocEquiv (X : Type*) (n : ℕ) : Line X n × X ≃ Line X (n+1) where
  toFun z := Fin.snoc z.1 z.2
  invFun a := (Fin.init a,a (Fin.last n))
  left_inv := by rintro ⟨x,b⟩; simp
  right_inv := by intro a; simp

theorem snoc_sum (f : Line X (n+1) → ℝ) :
    ∑ a, f a = ∑ b : Line X n, ∑ x, f (Fin.snoc b x) := by
  have e := Equiv.sum_comp (snocEquiv X n) f
  rw [Fintype.sum_prod_type] at e
  exact e.symm

def side (d : X) (x : Line X n) :=
  ∏ i, D (x i)*V (before d x i) (x i)

theorem before_snoc (b e : X) (x : Line X n) (i : Fin n) :
    before b (Fin.snoc x e) i.castSucc=before b x i := by
  simp only [before,Fin.coe_castSucc]
  split
  · rfl
  · rename_i ne
    rw [show (⟨i.val-1,by omega⟩ : Fin (n+1))=(⟨i.val-1,by omega⟩ : Fin n).castSucc from rfl,
      Fin.snoc_castSucc]

theorem before_last (b e : X) (x : Line X n) :
    before b (Fin.snoc x e) (Fin.last n)=lastOf b x := by
  cases n with
  | zero => rw [lastOf_zero]; exact before_zero _ _
  | succ n =>
    rw [show Fin.last (n+1)=(Fin.last n).succ from rfl,before_succ,
      Fin.snoc_castSucc,lastOf_succ]

theorem side_snoc (d z : X) (x : Line X n) :
    side D V d (Fin.snoc x z) = side D V d x * (D z * V (lastOf d x) z) := by
  rw [side,Fin.prod_univ_castSucc,before_last]
  simp only [before_snoc,Fin.snoc_castSucc,Fin.snoc_last,side]

theorem beam_snoc (a b : X) (x y : Line X n) :
    beam V (Fin.snoc x a) (Fin.snoc y b) = beam V x y * V a b := by
  rw [beam,Fin.prod_univ_castSucc]
  simp [beam]

theorem tri_column (s a₀ d₀ : X) (a d : Line X n) (h : Line X (n+2) → ℝ) :
    tri D V s (n+1) (Fin.cons a₀ a) (Fin.cons d₀ d) h =
    V a₀ d₀ * ∑ y : Line X n, beam V a y * side D V d₀ y *
      tri D V d₀ n y d (fun u => h (Fin.cons (lastOf a₀ a) u)) := by
  induction n with
  | zero =>
    rw [tri_one,Fin.cons_zero,Fin.cons_zero]
    simp [tri,beam,side,lastOf_zero,corn]
    left
    congr 2
  | succ n ih =>
    obtain ⟨⟨a,b⟩,rfl⟩ := (snocEquiv X n).surjective a
    obtain ⟨⟨d,e⟩,rfl⟩ := (snocEquiv X n).surjective d
    change tri D V s (n+2) (corn a₀ a b) (corn d₀ d e) h =
      V a₀ d₀ * ∑ y : Line X (n+1), beam V (Fin.snoc a b) y * side D V d₀ y *
      tri D V d₀ (n+1) y (Fin.snoc d e) (fun u => h (Fin.cons (lastOf a₀ (Fin.snoc a b)) u))
    rw [←Flip155.snoc_cons,←Flip155.snoc_cons,tri_push,ih,lastOf_succ,Fin.snoc_last,snoc_sum]
    congr 1
    apply sum_congr rfl
    intro y _
    simp only [grow_cons]
    rw [tri_glow,mul_sum]
    apply sum_congr rfl
    intro z _
    rw [beam_snoc,side_snoc]
    ring

theorem tri_peel (s a₀ d₀ b e : X) (a d : Line X n) (h : Line X (n+3) → ℝ) :
    tri D V s (n+2) (corn a₀ a b) (corn d₀ d e) h =
    V a₀ d₀ * ∑ y : Line X n, beam V a y * side D V d₀ y *
      tri D V d₀ n y d (glow D V b e h) := by
  rw [←Flip155.snoc_cons,←Flip155.snoc_cons,tri_push,tri_column]
  simp only [grow_cons]

#print axioms tri_column
#print axioms tri_peel
end Bridge155
