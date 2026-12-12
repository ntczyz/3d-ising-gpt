import Bridge154Wave
open scoped Matrix BigOperators
open Finset Tile148 Pauli149 Mirror150 Return150 Words151
noncomputable section
namespace Bridge154
variable {I J β : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable [Fintype β] [DecidableEq β]
local notation "W" => Config J
local notation "S" => Config (I ⊕ J) × β
local notation "RHS" => W × β

theorem wave_right (u : List I) (p : RHS → Bool) :
    gate (fun x : S => p (x.1 ∘ Sum.inr,x.2)) * wave J β u ∅ =
      wave J β u ∅ * gate p := by
  ext x y
  rw [gate,gate,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases h : (x.1 ∘ Sum.inr,x.2)=y
  · subst y
    exact mul_comm _ _
  simp [wave,h]

variable {M : Sq (Config (I ⊕ J) × β)} {N : Sq (Config J × β)} {u : List I}

theorem right_visit (act : M * wave J β u ∅ = wave J β u ∅ * N)
    (p : RHS → Bool) (n : ℕ) :
    visit M (fun x => p (x.1 ∘ Sum.inr,x.2)) n * wave J β u ∅ =
      wave J β u ∅ * visit N p n := by
  induction n with
  | zero => simp [visit]
  | succ n ih =>
    rw [Return150.step,Return150.step,Matrix.add_mul,Matrix.mul_add,
      Matrix.mul_assoc,Matrix.mul_assoc,wave_right,ih,
      ←Matrix.mul_assoc,act,←Matrix.mul_assoc,←Matrix.mul_assoc]
    have eo : gate (off (fun x : S => p (x.1 ∘ Sum.inr,x.2))) * wave J β u ∅ =
        wave J β u ∅ * gate (off p) := wave_right u (off p)
    rw [Matrix.mul_assoc M (gate _) (wave _ _ _ _),eo,←Matrix.mul_assoc M (wave _ _ _ _),act]
    simp only [Matrix.mul_assoc]

theorem right_cut (act : M * wave J β u ∅ = wave J β u ∅ * N)
    (j : J) (n : ℕ) :
    Return150.cut M (flag (Sum.inr j)) n * wave J β u ∅ =
      wave J β u ∅ * Return150.cut N (flag j) n := by
  rw [Return150.cut,Return150.cut,Matrix.mul_assoc]
  have e := right_visit act (flag j) n
  have f := wave_right (β:=β) u (flag j)
  have flagEq : flag (J:=β) (Sum.inr j : I ⊕ J) = (fun x => flag j (x.1 ∘ Sum.inr,x.2)) := rfl
  rw [flagEq]
  rw [e,←Matrix.mul_assoc,f,Matrix.mul_assoc]

theorem right_chain (act : M * wave J β u ∅ = wave J β u ∅ * N)
    (l : List J) (n : ℕ) :
    chain n M (l.map Sum.inr) * wave J β u ∅ =
      wave J β u ∅ * chain n N l := by
  induction l generalizing M N with
  | nil => exact act
  | cons j _ ih => exact ih (right_cut act j n)

theorem wave_port (act : M * wave J β u ∅ = wave J β u ∅ * N)
    (all : ∀ i,i∈u) : port M = port N := by
  ext a b
  have e := congrArg (fun Z : Matrix S RHS ℝ => Z (plus,a) (plus,b)) act
  simp only [Matrix.mul_apply] at e
  rw [sum_eq_single ((plus,b) : S),sum_eq_single ((plus,a) : RHS)] at e
  · simpa [port,wave,plus,chi,Diagonal148.color,Function.comp_def,show (fun _ : J => false)=plus from rfl] using e
  · intro x _ ne
    have neq : ((plus : Config (I ⊕ J)) ∘ Sum.inr,a) ≠ x := by
      intro e
      exact ne e.symm
    simp [wave,neq]
  · simp
  · intro x _ ne
    have neq : ¬((x.1 ∘ Sum.inr,x.2) = (plus,b) ∧ (∀ i∈u,x.1 (Sum.inl i)=false)) := by
      rintro ⟨h,f⟩
      apply ne
      apply Prod.ext
      · funext k
        cases k with
        | inl i => exact f i (all i)
        | inr j => exact congrFun (congrArg Prod.fst h) j
      · exact (Prod.mk.inj h).2
    rw [wave,if_neg neq,mul_zero]
  · simp

theorem compress (R : ℕ) (u : List I) (all : ∀ i,i∈u) (nd : u.Nodup)
    (w : List J) (X : Sq (Config J × β)) (t : ℝ) :
    port (chain R (base I t X) (Bridge153.order u w)) =
      port (chain R (Bridge153.iterate t R u.length X) w) := by
  have h := isolated_wave R X t u nd ∅ (by simp)
  rw [card_empty,pow_zero,one_smul] at h
  rw [Bridge153.order,chain_append]
  exact wave_port (right_chain h w R) all

#print axioms right_chain
#print axioms wave_port
#print axioms compress
end Bridge154
