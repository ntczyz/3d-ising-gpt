import Joint36Mirror

namespace Joint36Prefix
abbrev Tile := Nat × Nat
def pts (a : Tile) := if a.1=a.2 then [a.1] else [a.1,a.2]
def near (i j : Nat) : Bool := decide (i/3≤j/3+1 ∧ j/3≤i/3+1)
def bond (i j : Nat) : Bool :=
  (i/3==j/3 && (i+1==j || j+1==i)) || i+3==j || j+3==i
def multiplicity (a b : Tile) :=
  ((pts a).bind fun i => (pts b).filter (bond i)).length
def covered (ps : List Tile) (i : ℕ) := ps.any fun a => a.1==i || a.2==i
def allowed (i j : Nat) (old : List Tile) :=
  near i j && !covered old j && old.all fun a => multiplicity (i,j) a %2 == 0

-- Process vertices sequentially. The possible partner may lie outside the third column.
def leaves (bound : ℕ) : List Nat → List Tile → ℕ
 | [],_ => 1
 | i::remaining,old =>
   if covered old i then leaves bound remaining old else
   (((List.range bound).filter (fun j => allowed i j old)).map
       (fun j => leaves bound remaining ((i,j)::old))).sum
theorem three_prefixes :
    leaves 6 (List.range 3) []=8 ∧ leaves 9 (List.range 6) []=3 ∧
    leaves 12 (List.range 9) []=0 := by native_decide

theorem contains (ps : List Tile) (i : ℕ) : covered ps i=true ↔
    ∃ a∈ps, a.1=i ∨ a.2=i := by simp [covered,List.any_eq_true]
theorem sum_positive (xs : List ℕ) (a : ℕ) (h : a ∈ xs) (ha : 0<a) : 0<xs.sum := by
  induction xs with
  | nil => simp at h
  | cons b t ih =>
    rcases List.mem_cons.mp h with h|h
    · subst b; simp only [List.sum_cons]; omega
    · have pos:=ih h; simp only [List.sum_cons]; omega

-- In any genuine involution selecting the mate prescribed for the first
-- uncovered site follows one of the enumerated branches.
theorem exhaustive (p : ℕ → ℕ) (bound : ℕ) (s : List ℕ) (old : List Tile)
    (inv : ∀ i, p (p i)=i)
    (nearby : ∀ i∈s, near i (p i)=true ∧ p i<bound)
    (crossing : ∀ i∈s, ∀ a : Tile, a.2=p a.1 →
       a.1≠i → a.2≠i → multiplicity (i,p i) a %2=0)
    (agree : ∀ a∈old, a.2=p a.1) : 0 < leaves bound s old := by
  induction s generalizing old with
  | nil => simp [leaves]
  | cons i rem ih =>
    have nr:=nearby i (List.mem_cons_self ..)
    have nr' := fun j (hj : j∈rem) => nearby j (List.mem_cons_of_mem i hj)
    have cr' := fun j (hj : j∈rem) => crossing j (List.mem_cons_of_mem i hj)
    unfold leaves
    by_cases hit : covered old i=true
    · simp only [hit,if_true]
      exact ih old nr' cr' agree
    · simp only [hit,ite_false]
      have free : ∀ a∈old, a.1≠i ∧ a.2≠i := by
        intro a h
        exact ⟨fun eq => hit ((contains ..).2 ⟨a,h,Or.inl eq⟩),fun eq => hit ((contains ..).2 ⟨a,h,Or.inr eq⟩)⟩
      have vacant : covered old (p i)=false := by
        by_contra h
        have t : covered old (p i)=true := by cases k : covered old (p i) <;> simp_all
        obtain ⟨a,ha,h1|h2⟩:=(contains ..).1 t
        · exact (free _ ha).2 ((agree _ ha).trans ((congrArg p h1).trans (inv i)))
        · have u:=congrArg p ((agree _ ha).symm.trans h2)
          rw [inv,inv] at u
          exact (free _ ha).1 u
      have ok : allowed i (p i) old=true := by
        simp only [allowed,nr.1,vacant,Bool.not_false,Bool.true_and,List.all_eq_true,beq_iff_eq]
        exact fun a h => crossing i (List.mem_cons_self ..) a (agree _ h) (free _ h).1 (free _ h).2
      have mem : p i∈(List.range bound).filter (fun j => allowed i j old) :=
        List.mem_filter.mpr ⟨List.mem_range.mpr nr.2,ok⟩
      have extend : ∀ a∈(i,p i)::old, a.2=p a.1 := by
        intro a ha
        cases List.mem_cons.mp ha with
        | inl h => subst a; rfl
        | inr h => exact agree _ h
      exact sum_positive _ _ (List.mem_map_of_mem _ mem) (ih _ nr' cr' extend)

-- A width-W physical partition only needs the involution property for sites
-- in the graph; extending it by identity outside the graph preserves it.
theorem impossible (p : ℕ → ℕ) (inv : ∀ i, p (p i)=i)
    (nearby : ∀ i<9, near i (p i)=true)
    (crossing : ∀ i<9, ∀ a : Tile, a.2=p a.1 → a.1≠i → a.2≠i →
       multiplicity (i,p i) a %2=0) : False := by
  have h:=exhaustive p 12 (List.range 9) [] inv (by
    intro i hi
    have hn:=List.mem_range.mp hi
    have hnear:=nearby _ hn
    refine ⟨hnear,?_⟩
    have hc : i/3≤p i/3+1 ∧ p i/3≤i/3+1 := of_decide_eq_true hnear
    omega) (by intro i hi; exact crossing _ (List.mem_range.mp hi)) (by simp)
  rw [three_prefixes.2.2] at h
  omega
-- Four sign assignments isolate the Walsh coefficient of two distinct groups.
theorem mixed_difference (a b c d : ℤ) :
   (a+b+c+d)-(a-b+c-d)-(a+b-c-d)+(a-b-c+d)=4*d := by ring
theorem constant_mixed (a b c d : ℤ)
    (v1 : a+b+c+d=a-b+c-d) (v2 : a+b-c-d=a-b-c+d) : d=0 := by omega
def signedCount (s : List Bool) : ℤ := (s.map (fun a => if a then (-1:ℤ) else 1)).sum
theorem number_of_signs (s : List Bool) :
    signedCount s = (s.length:ℤ)-2*((s.filter id).length:ℤ) := by
  induction s with
  | nil => rfl
  | cons a t ih =>
    cases a <;> simp_all [signedCount,List.filter_cons] <;> omega
theorem zero_even (s : List Bool) (h : signedCount s=0) : s.length%2=0 := by
  have hh:=number_of_signs s
  omega
end Joint36Prefix


