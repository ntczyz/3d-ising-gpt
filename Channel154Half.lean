import Channel154Failure

/-! A second-order closure for retained rows spanning the hidden columns.
    Fixing one exterior spin realizes the lower bound exactly. -/
open Mirror150 Finset Tile148 Pauli149
open scoped Matrix BigOperators
noncomputable section
namespace Channel154
variable {X J I : Type*} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]
    [Fintype I] [DecidableEq I]
variable {W R : Sq X} {S : Finset X} {t : ℝ}

def mismatch (W R : Sq X) (S : Finset X) (i j : X) :=
  W i j - ∑ s ∈ S,R i s * W s j

def Spans (W R : Sq X) (S : Finset X) : Prop :=
  ∀ i j, j∉S → mismatch W R S i j=0

def first (W R : Sq X) (A : X → Sq J) (o s : X) :=
  ∑ i,(W o i * R i s) • A i

def second (W R : Sq X) (S : Finset X) (A : X → Sq J) (o s : X) :=
  ∑ i,(W o i * mismatch W R S i s) • (A i * A s)

theorem row_span (ok : Spans W R S) (A : X → Sq J) (B : X → Sq J) (n : ℕ) (i : X) :
    walk W A B (n+1) i =
      ∑ s ∈ S,(R i s • walk W A B (n+1) s +
        mismatch W R S i s • (A s*walk W A B n s)) := by
  rw [sum_add_distrib]
  have g : (∑ s∈S,mismatch W R S i s • (A s*walk W A B n s)) =
      ∑ s,mismatch W R S i s • (A s*walk W A B n s) := by
    apply sum_subset (subset_univ S)
    intro s _ hs
    rw [ok i s hs,zero_smul]
  rw [g]
  simp only [walk,mismatch,Finset.smul_sum,Finset.sum_smul,smul_smul,sub_smul,
    sum_sub_distrib]
  rw [sum_comm (s:=S),add_sub_cancel]

theorem closed (ok : Spans W R S) (A : X → Sq J) (B : X → Sq J) (n : ℕ) (o : X) :
    walk W A B (n+2) o = ∑ s∈S,(first W R A o s * walk W A B (n+1) s +
      second W R S A o s * walk W A B n s) := by
  rw [walk]
  simp only [first,second,Finset.sum_mul,Matrix.smul_mul,mul_assoc,←sum_add_distrib]
  rw [sum_comm (s:=S)]
  apply sum_congr rfl
  intro i _
  rw [row_span ok,Finset.mul_sum,Finset.smul_sum]
  apply sum_congr rfl
  intro s _
  rw [mul_add,smul_add,Matrix.mul_smul,Matrix.mul_smul,smul_smul,smul_smul]

theorem observed_closed (ok : Spans W R S) (A : X → Sq J) (b : X×J → ℝ) (n : ℕ) (o : X) :
    observed (transfer W A) o b (n+2) =
    ∑ s∈S,(first W R A o s *ᵥ observed (transfer W A) s b (n+1) +
      second W R S A o s *ᵥ observed (transfer W A) s b n) := by
  funext x
  let B : X → Sq J := fun i j _ => b (i,j)
  have e (i : X) (y : J) (m : ℕ) :
      observed (transfer W A) i b m y = walk W A B m i y x :=
    column W A B x m i y
  simp only [Finset.sum_apply,Pi.add_apply,Matrix.mulVec,Matrix.dotProduct,e]
  have h := congrArg (fun P : Sq J => P x x) (closed ok A B n o)
  simpa only [Matrix.sum_apply,Matrix.add_apply,Matrix.mul_apply] using h

def keep (i : I) := univ.filter (fun x : Config I => x i=false)
def reset (i : I) (x : Config I) := if x i then changeAt i x else x
def liftRatio (t : ℝ) (i : I) (x : Config I) := if x i then (1+t)/(1-t) else 1
def halfRule (t : ℝ) (i : I) : Sq (Config I) :=
  fun x y => if reset i x=y then liftRatio t i x else 0

theorem reset_kept (i : I) (x : Config I) : reset i x∈keep i := by
  cases h : x i <;> simp [reset,h,keep,changeAt,Tile148.flip,mask]

theorem doubled (i : I) : 2*(keep i).card = Fintype.card (Config I) := by
  have u : (keep i)ᶜ = univ.filter (fun x : Config I => x i=true) := by
    ext x
    cases h : x i <;> simp [keep,h]
  have p : (keep i).card = (keep i)ᶜ.card := by
    rw [u]
    apply card_bij (fun x _ => changeAt i x)
    · intro x h
      have k := (mem_filter.mp h).2
      simp [changeAt,Tile148.flip,mask,k]
    · intro a _ b _ eq
      exact (change_twice i).injective eq
    · intro y h
      have k := (mem_filter.mp h).2
      exact ⟨changeAt i y,by simp [keep,changeAt,Tile148.flip,mask,k],change_twice i y⟩
  rw [two_mul]
  exact (congrArg (fun m => (keep i).card+m) p).trans (card_add_card_compl _)

theorem keep_spans (i : I) (lt : t<1) :
    Spans (V t) (halfRule t i) (keep i) := by
  intro x y h
  have e : y i=true := by simpa [keep] using h
  rw [mismatch]
  simp only [halfRule,ite_mul,zero_mul,sum_ite_eq,reset_kept,ite_true]
  rw [sub_eq_zero]
  cases f : x i with
  | false => simp [reset,liftRatio,f]
  | true =>
    simp only [reset,liftRatio,f,ite_true]
    have k := edge_move t i y x
    rw [e,f] at k
    have sym (a b : Config I) : V t b a=V t a b :=
      congrArg (fun P : Sq (Config I) => P a b) (V_symm t)
    rw [sym x y,sym (changeAt i x) y] at k
    norm_num [edge,spin] at k
    rw [div_mul_eq_mul_div,eq_div_iff (sub_pos.mpr lt).ne']
    linarith only [k]

#print axioms row_span
#print axioms closed
#print axioms observed_closed
#print axioms doubled
#print axioms keep_spans
end Channel154

