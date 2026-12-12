import Bridge154
import Mirror149Walsh
open scoped Matrix BigOperators
open Bridge153 (avg diff pairStep block_return change_basis iterate)
open Finset Tile148 Pauli149 Mirror150 Return150
noncomputable section
namespace Bridge154
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
local notation "U" => Config I
local notation "W" => Config J
variable {β : Type*} [Fintype β] [DecidableEq β]
local notation "S" => Config (I ⊕ J) × β
local notation "RHS" => W × β

def wave (J β : Type*) [Fintype J] [DecidableEq J] [DecidableEq β] (u : List I) (D : Finset I) :
    Matrix (Config (I ⊕ J) × β) (Config J × β) ℝ := fun x y =>
    if (x.1 ∘ Sum.inr, x.2)=y ∧ (∀ k∈u, x.1 (Sum.inl k)=false) then chi D (x.1 ∘ Sum.inl) else 0

def base (I : Type*) [Fintype I] [DecidableEq I] (t : ℝ) (X : Sq (W × β)) : Sq (Config (I ⊕ J) × β) :=
  fun x y => V t (x.1 ∘ Sum.inl) (y.1 ∘ Sum.inl) * X (x.1 ∘ Sum.inr,x.2) (y.1 ∘ Sum.inr,y.2)

theorem start_wave (X : Sq (W × β)) (t : ℝ) (D : Finset I) :
    base I t X * wave J β [] D = wave J β [] D * (t^D.card • X) := by
  ext x y
  let a := x.1 ∘ Sum.inl
  let b := (x.1 ∘ Sum.inr, x.2)
  let f := fun c : U => fun d : RHS => (V t a c * X b d) * (if d = y then chi D c else 0)
  let e := (Equiv.prodCongr (Equiv.sumArrowEquivProdArrow I J Bool) (Equiv.refl β)).trans
    (Equiv.prodAssoc U W β)
  have reindex := Equiv.sum_comp e
    (fun z => f z.1 z.2)
  conv_rhs at reindex => rw [Fintype.sum_prod_type]
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [base,glue,Matrix.smul_apply,smul_eq_mul,wave,List.not_mem_nil,
    false_implies,forall_true_left,implies_true,and_true]
  refine reindex.trans ?_
  have h : ∑ c : U, V t a c * chi D c = t^D.card * chi D a :=
    Mirror149.V_chi t D a
  have e (c : U) : (∑ d : RHS, f c d) = V t a c * chi D c * X b y := by
    simp [f,mul_ite]
    ring
  rw [sum_congr rfl (fun c _ => e c),←sum_mul,h]
  simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  change _ = chi D a * (t^D.card * X b y)
  ring

theorem wave_next (u : List I) (D : Finset I) (i : I) :
    gate (flag (Sum.inl i : I ⊕ J)) * wave J β u D =
      wave J β (u++[i]) D := by
  ext x y
  rw [gate,Matrix.diagonal_mul]
  cases h : x.1 (Sum.inl i) <;> simp [wave,flag,pin,h,or_imp,forall_and]

theorem wave_split (u : List I) (D : Finset I) (i : I) (fresh : i∉D) :
    wave J β (u++[i]) D - (wave J β u D - wave J β (u++[i]) D) = wave J β u (insert i D) := by
  ext x y
  cases h : x.1 (Sum.inl i) <;>
    simp [wave,chi,Diagonal148.color,prod_insert fresh,spin,h,or_imp,forall_and]
  split <;> simp

theorem wave_return (u : List I) (D : Finset I) (i : I) (fresh : i∉D)
    (M : Sq (Config (I ⊕ J) × β)) (A B : Sq (W × β))
    (a : M * wave J β u D = wave J β u D * A)
    (b : M * wave J β u (insert i D) = wave J β u (insert i D) * B) (R : ℕ) :
    Return150.cut M (flag (Sum.inl i)) R * wave J β (u++[i]) D =
      wave J β (u++[i]) D * pairStep (avg A B) (diff A B) R := by
  let P := wave J β (u++[i]) D
  let N := wave J β u D - P
  let p := flag (J:=β) (Sum.inl i : I ⊕ J)
  have hp : gate p * P=P := by
    dsimp only [P,p]
    rw [←wave_next,←Matrix.mul_assoc,Mirror150.idempotent]
  have hn : gate p * N=0 := by
    rw [show N=wave J β u D-P from rfl,Matrix.mul_sub,hp,wave_next]
    exact sub_self _
  have ap : M * (P+N) = (P+N) * A := by
    dsimp only [N]; rw [add_sub_cancel,a]
  have bn : M * (P-N) = (P-N) * B := by
    rw [show P-N=wave J β u (insert i D) from wave_split u D i fresh,b]
  have ab := change_basis ap bn
  exact block_return hp hn ab.1 ab.2 R

theorem isolated_wave (R : ℕ) (X : Sq (W × β)) (t : ℝ) (u : List I) (nd : u.Nodup)
    (D : Finset I) (rem : ∀ k∈u, k∉D) :
    chain R (base I t X) (u.map Sum.inl) * wave J β u D =
      wave J β u D * iterate t R u.length (t^D.card • X) := by
  induction u using List.reverseRecOn generalizing D with
  | nil => exact start_wave X t D
  | append_singleton u i ih =>
    have f : i∉D := rem i (by simp)
    have r (k : I) (hk : k∈u) : k∉D := rem k (by simp [hk])
    have r' (k : I) (hk : k∈u) : k∉insert i D := by
      have ne : k≠i := fun e => (List.nodup_append.mp nd).2.2 hk (by simp [e])
      simp [ne,r k hk]
    have b := ih nd.of_append_left (insert i D) r'
    rw [card_insert_of_not_mem f,pow_succ',mul_smul] at b
    rw [List.map_append,chain_append,List.map_singleton,chain,chain,
      List.length_append,List.length_singleton,Bridge153.iterate]
    exact wave_return u D i f _ _ _ (ih nd.of_append_left D r) b R

#print axioms isolated_wave
#print axioms start_wave
#print axioms wave_return
end Bridge154
