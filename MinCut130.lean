import CubicBranch130

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace MinCut130
open RectGas130 RectMono130
open scoped BigOperators

abbrev V := vertices 3 2 2
abbrev S := V → Bool
def boxEdges := sites 3 2 2
def wall (s : S) := occupied 3 2 2 (extend s)
def pointNo (n : ℕ) : V := (⟨n/9%4,by omega⟩,⟨n/3%3,by omega⟩,⟨n%3,by omega⟩)
def number (p : V) := 9*p.1.val + 3*p.2.1.val + p.2.2.val
def a := pointNo 13
def b := pointNo 22
def root := pointNo 0
def edge (p q : V) : Bond :=
  if p.1≠q.1 then .x (min p.1.val q.1.val) p.2.1.val p.2.2.val
  else if p.2.1≠q.2.1 then .y p.1.val (min p.2.1.val q.2.1.val) p.2.2.val
  else .z p.1.val p.2.1.val (min p.2.2.val q.2.2.val)
def legal (p q : V) := edge p q∈boxEdges ∧
  ((left 3 2 2 (edge p q)=p ∧ right 3 2 2 (edge p q)=q) ∨
   (left 3 2 2 (edge p q)=q ∧ right 3 2 2 (edge p q)=p))
instance (p q : V) : Decidable (legal p q) := by unfold legal; infer_instance

theorem cut_step {p q : V} (h : legal p q) (s : S) :
    edge p q∈wall s ↔ s p≠s q := by
  have he := h.1
  change edge p q∈sites 3 2 2 at he
  have endpoint (u v : Bool) : xor u v=true ↔ u≠v := by cases u <;> cases v <;> decide
  simp only [wall,occupied,Finset.mem_filter,he,true_and,read_eq,spinAt,
    at_point s _ (valid he).1,at_point s _ (valid he).2,endpoint]
  change s (left 3 2 2 _) ≠ s (right 3 2 2 _) ↔ _
  rcases h.2 with ⟨x,y⟩|⟨x,y⟩
  · rw [x,y]
  · rw [x,y,ne_comm]

def pathSet (v : V) : List V → Finset Bond
  | [] => ∅
  | p::t => insert (edge v p) (pathSet p t)
def good (goal : V) (v : V) : List V → Bool
  | [] => decide (v=goal)
  | p::t => decide (legal v p) && good goal p t

theorem path_hit (s : S) (goal v : V) (path : List V) (h : good goal v path=true)
    (split : s v≠s goal) : ∃ e∈pathSet v path,e∈wall s := by
  induction path generalizing v with
  | nil => have hh : v=goal := of_decide_eq_true h; exact (split (congrArg s hh)).elim
  | cons q t ih =>
    have hh : decide (legal v q)=true ∧ good goal q t=true := by simpa [good] using h
    obtain ⟨legalEdge,ht⟩ := hh
    by_cases changed : s v ≠ s q
    · exact ⟨edge v q,Finset.mem_insert_self _ _,(cut_step (of_decide_eq_true legalEdge) s).2 changed⟩
    · obtain ⟨e,he,hit⟩ := ih q ht (fun eq => split ((not_ne_iff.mp changed).trans eq))
      exact ⟨e,Finset.mem_insert_of_mem he,hit⟩

def routes : Fin 6 → List V := fun i => ((#[
  [4,1,0,9,18,27,28,31,22],
  [10,19,22],
  [12,21,22],
  [22],
  [16,25,22],
  [14,23,22]] : Array (List ℕ))[i.val]!).map pointNo
def used (i : Fin 6) := pathSet a (routes i)
def allUsed := Finset.univ.biUnion used
theorem paths_ok : ∀ i : Fin 6, good b a (routes i)=true := by decide
theorem separate : ∀ i j : Fin 6,i≠j → Disjoint (used i) (used j) := by decide

def outsideRoute (p : V) : List V := ((#[
  [],
  [10,9,12,3,0],
  [5,4,3,0],
  [0],
  [3,0],
  [4,3,0],
  [3,0],
  [6,3,0],
  [7,6,3,0],
  [12,3,0],
  [9,12,3,0],
  [10,9,12,3,0],
  [3,0],
  [],
  [5,4,3,0],
  [12,3,0],
  [15,12,3,0],
  [16,15,12,3,0],
  [21,24,15,12,3,0],
  [20,11,10,9,12,3,0],
  [11,10,9,12,3,0],
  [24,15,12,3,0],
  [],
  [20,11,10,9,12,3,0],
  [15,12,3,0],
  [24,15,12,3,0],
  [25,24,15,12,3,0],
  [30,33,24,15,12,3,0],
  [29,20,11,10,9,12,3,0],
  [20,11,10,9,12,3,0],
  [33,24,15,12,3,0],
  [30,33,24,15,12,3,0],
  [29,20,11,10,9,12,3,0],
  [24,15,12,3,0],
  [33,24,15,12,3,0],
  [34,33,24,15,12,3,0]] : Array (List ℕ))[number p]!).map pointNo

theorem outside_ok : ∀ p : V,p≠a → p≠b → good root p (outsideRoute p)=true ∧
    Disjoint (pathSet p (outsideRoute p)) allUsed := by decide

theorem six_cut (s : S) (split : s a ≠ s b) :
    6≤(wall s).card ∧ ((wall s).card≤6 → ∀ p : V,p≠a → p≠b → s p=s root) := by
  classical
  choose w hw hc using (fun i : Fin 6 => path_hit s b a (routes i) (paths_ok i) split)
  have inj : Function.Injective w := by
    intro i j eq
    by_contra neq
    exact Finset.disjoint_left.mp (separate i j neq) (hw i) (eq ▸ hw j)
  let W := Finset.univ.image w
  have wcard : W.card=6 := by simp [W,Finset.card_image_of_injective _ inj]
  have sub : W⊆wall s := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hc i
  refine ⟨wcard ▸ Finset.card_le_card sub, fun low p pa pb => ?_⟩
  have eq := Finset.eq_of_subset_of_card_le sub (low.trans_eq wcard.symm)
  by_contra diff
  obtain ⟨e,here,hit⟩ := path_hit s root p (outsideRoute p) (outside_ok p pa pb).1 diff
  have inW : e∈W := eq.symm ▸ hit
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp inW
  exact Finset.disjoint_left.mp (outside_ok p pa pb).2 here
    (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hw i⟩)


def witness (r : Bool × Bool) (p : V) : Bool :=
  if p=a then r.1 else if p=b then !r.1 else r.2
theorem variants : ∀ r : Bool × Bool,
    witness r a ≠ witness r b ∧ (wall (witness r)).card=6 ∧ witness r a=r.1 ∧ witness r root=r.2 := by
  decide
theorem inj_witness : Function.Injective witness := by
  intro q r eq
  exact Prod.ext (((variants q).2.2.1.symm.trans (congrFun eq a)).trans (variants r).2.2.1)
    (((variants q).2.2.2.symm.trans (congrFun eq root)).trans (variants r).2.2.2)
theorem classify (s : S) (h : s a≠s b) (small : (wall s).card≤6) : s=witness (s a,s root) := by
  funext p
  by_cases pa : p=a
  · simp [witness,pa]
  by_cases pb : p=b
  · subst p
    have neg : s b=(!s a) := by cases e : s a <;> cases f : s b <;> simp_all
    simp [witness,pa,neg]
  · simp [witness,pa,pb,(six_cut s h).2 small p pa pb]

noncomputable section
open IntegerWall130 PowerSeries
abbrev Q : ISeries := ∑ s : S,spinWt 3 2 2 weight s
abbrev num : ISeries := ∑ s : S, (if s a ≠ s b then (X:ISeries)^(wall s).card+(X:ISeries)^(wall s).card else 0)
abbrev D : ISeries := defect (grid 3 2 2) (sites 3 2 2) (mark 1)

theorem top_id : D*Q=num := by
  rw [show D*Q = _ from IntegerWall130.free_spin_identity 3 2 2 (mark 1) (mark_valid 1)]
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  have eta : ends (extend s) (mark 1)=(s a,s b) := by rfl
  simp only [observable,eta,spinWt,weight,Finset.prod_const,wall]
  cases s a <;> cases s b <;> simp [spinSign]

theorem qzero : coeff ℤ 0 Q = 2 := by
  rw [coeff_zero_eq_constantCoeff_apply]
  simp only [Q,spinWt,physical,map_mul,map_ofNat,constant_one,mul_one]

theorem num_coeff (k : ℕ) (hk : k≤6) : coeff ℤ k num = if k=6 then 8 else 0 := by
  classical
  let term (s : S) : ℤ := if s a≠s b ∧ k=(wall s).card then 2 else 0
  have rootSum : coeff ℤ k num=∑ s : S,term s := by
    rw [num,map_sum]
    apply Finset.sum_congr rfl
    intro s _
    by_cases split : s a≠s b <;> by_cases degree : k=(wall s).card <;>
      simp [term,split,degree,PowerSeries.coeff_X_pow]
  rw [rootSum]
  let states := Finset.univ.image witness
  have restricted : (∑ s∈states,term s)=(∑ s : S,term s) :=
    Finset.sum_subset (Finset.subset_univ _) (by
      intro s _ hs
      simp only [term,ite_eq_right_iff]
      intro h
      exact (hs (Finset.mem_image.mpr ⟨(s a,s root),Finset.mem_univ _,(classify s h.1 (h.2 ▸ hk)).symm⟩)).elim)
  rw [←restricted]
  dsimp only [states]
  rw [Finset.sum_image (fun _ _ _ _ e => inj_witness e)]
  simp only [term,(variants _).1,(variants _).2.1,true_and]
  by_cases h : k=6
  · simp [h]
    decide
  · simp [h]

theorem row_first (k : ℕ) (hk : k≤6) :
    LexThermo130.row (CubicBranch130.boxes 1) k = if k=6 then 4 else 0 := by
  change coeff ℤ k D = _
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have co := congrArg (coeff ℤ k) top_id
    rw [coeff_mul,num_coeff k hk,Finset.sum_eq_single (k,0)] at co
    · rw [qzero] at co
      by_cases h : k=6 <;> simp [h] at co ⊢ <;> omega
    · intro j hj ne
      have eqn := Finset.mem_antidiagonal.mp hj
      have lt : j.1<k := by
        by_contra! hy
        apply ne
        apply Prod.ext <;> omega
      rw [ih j.1 lt (by omega),if_neg (by omega),zero_mul]
    · exact fun h => (h (Finset.mem_antidiagonal.mpr (Nat.add_zero _))).elim

end

end MinCut130
