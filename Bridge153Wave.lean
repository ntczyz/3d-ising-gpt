import Bridge153Step
import Mirror149Walsh
open scoped Matrix BigOperators
open Finset Tile148 Pauli149 Mirror150 Return150
noncomputable section
namespace Bridge153
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
local notation "U" => Config I
local notation "W" => Config J

def wave (J : Type*) [Fintype J] [DecidableEq J] (u : List I) (D : Finset I) :
    Matrix (Config (I ⊕ J)) (Config J) ℝ := fun x y =>
    if x ∘ Sum.inr=y ∧ (∀ k∈u, x (Sum.inl k)=false) then chi D (x ∘ Sum.inl) else 0

def base (I : Type*) [Fintype I] [DecidableEq I] (t : ℝ) (X : Mat J) : Mat (I ⊕ J) :=
  glue (fun a b => V t a b • X)

theorem start_wave (X : Mat J) (t : ℝ) (D : Finset I) :
    base I t X * wave J [] D = wave J [] D * (t^D.card • X) := by
  ext x y
  let a := x ∘ Sum.inl
  let b := x ∘ Sum.inr
  let f := fun c : U => fun d : W => (V t a c * X b d) * (if d = y then chi D c else 0)
  have reindex := Equiv.sum_comp (Equiv.sumArrowEquivProdArrow I J Bool)
    (fun z => f z.1 z.2)
  rw [Fintype.sum_prod_type] at reindex
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [base,glue,Matrix.smul_apply,smul_eq_mul,wave,List.not_mem_nil,
    false_implies,forall_true_left,implies_true,and_true]
  refine reindex.trans ?_
  have h : ∑ c : U, V t a c * chi D c = t^D.card * chi D a :=
    Mirror149.V_chi t D a
  have e (c : U) : (∑ d : W, f c d) = V t a c * chi D c * X b y := by
    simp [f,mul_ite]
    ring
  rw [sum_congr rfl (fun c _ => e c),←sum_mul,h]
  simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  change _ = chi D a * (t^D.card * X b y)
  ring

theorem wave_next (u : List I) (D : Finset I) (i : I) :
    gate (pin (Sum.inl i : I ⊕ J)) * wave J u D =
      wave J (u++[i]) D := by
  ext x y
  rw [gate,Matrix.diagonal_mul]
  cases h : x (Sum.inl i) <;> simp [wave,pin,h,or_imp,forall_and]

theorem wave_split (u : List I) (D : Finset I) (i : I) (fresh : i∉D) :
    wave J (u++[i]) D - (wave J u D - wave J (u++[i]) D) = wave J u (insert i D) := by
  ext x y
  cases h : x (Sum.inl i) <;>
    simp [wave,chi,Diagonal148.color,prod_insert fresh,spin,h,or_imp,forall_and]
  split <;> simp

theorem wave_return (u : List I) (D : Finset I) (i : I) (fresh : i∉D)
    (M : Mat (I ⊕ J)) (A B : Mat J)
    (a : M * wave J u D = wave J u D * A)
    (b : M * wave J u (insert i D) = wave J u (insert i D) * B) (R : ℕ) :
    Return150.cut M (pin (Sum.inl i)) R * wave J (u++[i]) D =
      wave J (u++[i]) D * pairStep (avg A B) (diff A B) R := by
  let P := wave J (u++[i]) D
  let N := wave J u D - P
  let p := pin (Sum.inl i : I ⊕ J)
  have hp : gate p * P=P := by
    dsimp only [P,p]
    rw [←wave_next,←Matrix.mul_assoc,Mirror150.idempotent]
  have hn : gate p * N=0 := by
    rw [show N=wave J u D-P from rfl,Matrix.mul_sub,hp,wave_next]
    exact sub_self _
  have ap : M * (P+N) = (P+N) * A := by
    dsimp only [N]; rw [add_sub_cancel,a]
  have bn : M * (P-N) = (P-N) * B := by
    rw [show P-N=wave J u (insert i D) from wave_split u D i fresh,b]
  have ab := change_basis ap bn
  exact block_return hp hn ab.1 ab.2 R

#print axioms start_wave
#print axioms wave_return
end Bridge153
