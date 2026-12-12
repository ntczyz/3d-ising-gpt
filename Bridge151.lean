import Local151
open scoped BigOperators
open Finset Tile148 Local151
noncomputable section
namespace Bridge151
variable {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E]

-- An absent vertex denotes a fixed + boundary. Several edges may have the same endpoints.
structure Graph (S E : Type*) where
  src : E → Option S
  dst : E → Option S
  bond : E → Bool → Bool → ℝ
  pos : ∀ e x y, 0 < bond e x y

def bit (x : Config S) : Option S → Bool
  | none => false
  | some i => x i

def inside (C : Finset S) (v : Option S) := ∃ i : C, v=some i.val
def separate (G : Graph S E) (C : Finset S) :=
  ∀ e, inside C (G.src e) → ¬ inside C (G.dst e)

def fill (C : Finset S) (x : Config S) (s : Config C) : Config S :=
  fun i => if h : i ∈ C then s ⟨i,h⟩ else x i

theorem exterior {C : Finset S} (x : Config S) (s : Config C) {v : Option S}
    (hv : ¬ inside C v) : bit (fill C x s) v = bit x v := by
  cases v with
  | none => rfl
  | some i =>
    have h : i ∉ C := fun hi => hv ⟨⟨i,hi⟩,rfl⟩
    simp [bit,fill,h]

theorem interior (C : Finset S) (x : Config S) (s : Config C) (i : C) :
    bit (fill C x s) (some i.val) = s i := by simp [bit,fill,i.property]

def W (G : Graph S E) (x : Config S) :=
   ∏ e, G.bond e (bit x (G.src e)) (bit x (G.dst e))

def site (G : Graph S E) (x : Config S) (i : S) (b : Bool) (e : E) :=
   if G.src e = some i then G.bond e b (bit x (G.dst e))
   else if G.dst e = some i then G.bond e (bit x (G.src e)) b else 1

def field (G : Graph S E) (x : Config S) (i : S) (b : Bool) :=
   ∏ e, site G x i b e

def outer (G : Graph S E) (C : Finset S) (x : Config S) (e : E) : ℝ := by
  classical
  exact if inside C (G.src e) ∨ inside C (G.dst e) then 1
     else G.bond e (bit x (G.src e)) (bit x (G.dst e))

theorem outside_pos (G : Graph S E) (C : Finset S) (x : Config S) (e : E) :
    0 < outer G C x e := by
  unfold outer
  split
  · exact zero_lt_one
  exact G.pos _ _ _

theorem field_pos (G : Graph S E) (x : Config S) (i : S) (b : Bool) :
    0 < field G x i b := by
  apply prod_pos
  intro e _
  unfold site
  split
  · exact G.pos _ _ _
  split
  · exact G.pos _ _ _
  exact zero_lt_one

theorem field_fixed {G : Graph S E} {C : Finset S} (ok : separate G C)
    (x : Config S) (s : Config C) (i : C) :
    field G (fill C x s) i.val = field G x i.val := by
  funext b
  apply prod_congr rfl
  intro e _
  unfold site
  split
  · rename_i h
    rw [exterior x s (ok e ⟨i,h⟩)]
  split
  · rename_i h
    rw [exterior x s (show ¬inside C (G.src e) from fun k => ok e k ⟨i,h⟩)]
  rfl

theorem one_factor {G : Graph S E} {C : Finset S} (ok : separate G C)
    (x : Config S) (s : Config C) (e : E) :
    G.bond e (bit (fill C x s) (G.src e)) (bit (fill C x s) (G.dst e)) =
       outer G C x e * ∏ i : C, site G x i.val (s i) e := by
  classical
  unfold outer
  by_cases a : inside C (G.src e)
  · rw [if_pos (Or.inl a),one_mul,exterior x s (ok e a)]
    obtain ⟨i,hi⟩ := a
    rw [prod_eq_single_of_mem i (mem_univ _),hi,interior,site,if_pos hi]
    intro j _ ne
    have h : G.src e ≠ some j.val := by
      intro hj
      exact ne (Subtype.ext (Option.some.inj (hj.symm.trans hi)))
    rw [site,if_neg h,if_neg (show G.dst e ≠ some j.val from fun h' => ok e ⟨i,hi⟩ ⟨j,h'⟩)]
  by_cases b : inside C (G.dst e)
  · rw [if_pos (Or.inr b),one_mul,exterior x s a]
    obtain ⟨i,hi⟩ := b
    rw [prod_eq_single_of_mem i (mem_univ _),hi,interior,site,
        if_neg (show G.src e ≠ some i.val from fun h => a ⟨i,h⟩),if_pos hi]
    intro j _ ne
    have h : G.dst e ≠ some j.val := by
      intro hj
      exact ne (Subtype.ext (Option.some.inj (hj.symm.trans hi)))
    rw [site,if_neg (show G.src e ≠ some j.val from fun h' => a ⟨j,h'⟩),if_neg h]
  rw [if_neg (not_or.mpr ⟨a,b⟩),exterior x s a,exterior x s b]
  have k (i : C) : site G x i.val (s i) e = 1 := by
    rw [site,if_neg (show G.src e ≠ some i.val from fun h => a ⟨i,h⟩),
      if_neg (show G.dst e ≠ some i.val from fun h => b ⟨i,h⟩)]
  rw [prod_eq_one (fun i _ => k i),mul_one]

theorem factor {G : Graph S E} {C : Finset S} (ok : separate G C)
    (x : Config S) (s : Config C) :
    W G (fill C x s) = (∏ e, outer G C x e) * ∏ i : C, field G x i.val (s i) := by
  unfold W field
  rw [prod_congr rfl (fun e _ => one_factor ok x s e),prod_mul_distrib,prod_comm]

#print axioms field_fixed
#print axioms factor
end Bridge151
