import Words151
import Fold151Rank
import Bridge151Ising

/-! The admissibility of a physical trajectory only depends on
    the first failed pin of each layer. -/
open Finset Words151 Mirror150 Return150 Tile148 Pauli149 Fold151Rank
noncomputable section
namespace Words151Rank

section Language
variable {J : Type*} [Fintype J] [DecidableEq J]
variable {s p : J → Bool} {A : Lang J} {r : J → ℕ} {d : ℕ}

def respects (r : J → ℕ) (A : Lang J) :=
  ∀ ⦃i j u v : J⦄ ⦃a b : List J⦄, a ∈ A i j →
    r i=r u → r j=r v → a.map r=b.map r → b ∈ A u v

-- Equal label lists can be cut at the very same physical position.
theorem map_cut (r : J → ℕ) {a b c : List J} {x : J}
    (e : (a ++ x::b).map r = c.map r) :
    ∃ u y v, c = u ++ y::v ∧ a.map r=u.map r ∧ r x=r y ∧ b.map r=v.map r := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => simp at e
    | cons y v =>
      exact ⟨[],y,v,rfl,rfl,List.cons.inj e⟩
  | cons z t ih =>
    cases c with
    | nil => simp at e
    | cons w c =>
      have k : r z=r w ∧ (t ++ x::b).map r=c.map r := List.cons.inj e
      obtain ⟨u,y,v,rfl,a1,a2,a3⟩ := ih k.2
      exact ⟨w::u,y,v,rfl,congrArg₂ List.cons k.1 a1,a2,a3⟩

theorem seek_same (ok : valid A s d) (keep : respects r A)
    (guard : ∀ x y, r x=r y → s x=true → s y=true → p x=p y)
    (n : ℕ) : respects r (seek A p n) := by
  induction n with
  | zero =>
    intro i j u v a b h
    simp [seek] at h
  | succ n ih =>
    intro i j u v a b h ei ej e
    rw [seek,mem_union] at h ⊢
    rcases h with h|h
    · left
      split at h
      · rename_i hp
        have h' := keep h ei ej e
        have g := guard j v ej (ok _ _ _ h).2.1 (ok _ _ _ h').2.1
        rw [←g,if_pos hp]
        exact h'
      · simp at h
    · right
      obtain ⟨x,mx,hx⟩ := mem_biUnion.mp h
      obtain ⟨a,ha,c,hc,rfl⟩ := mem_via.mp hx
      obtain ⟨a',y,c',rfl,e1,e2,e3⟩ := map_cut r e
      have h' := keep ha ei e2 e1
      have g := guard x y e2 (ok _ _ _ ha).2.1 (ok _ _ _ h').2.1
      have my : y ∈ misses p := mem_filter.mpr ⟨mem_univ _,g.symm.trans (mem_filter.mp mx).2⟩
      exact mem_biUnion.mpr ⟨y,my,mem_via.mpr ⟨a',h',c',ih hc e2 ej e3,rfl⟩⟩

theorem narrow_same (ok : valid A s d) (keep : respects r A)
    (guard : ∀ x y, r x=r y → s x=true → s y=true → p x=p y)
    (n : ℕ) : respects r (narrow A p n) := by
  intro i j u v a b h ei ej e
  unfold narrow at *
  split at h
  · rename_i hp
    have h' := seek_same ok keep guard n h ei ej e
    have g := guard i u ei (seek_spec ok p n _ _ _ h).1 (seek_spec ok p n _ _ _ h').1
    rw [←g,if_pos hp]
    exact h'
  · simp at h

theorem atom_same (r : J → ℕ) : respects r atom := by
  intro i j u v a b h _ _ e
  obtain rfl := mem_singleton.mp h
  exact mem_singleton.mpr (List.map_eq_nil.mp e.symm)

end Language

variable {I : Type*} [Fintype I] [DecidableEq I] {n k m : ℕ} {l : List I}
variable {x y : Config I} {i : I}

theorem pin_same (e : rank (i::l) x=rank (i::l) y) : pin i x=pin i y := by
  have a := rank_positive l x
  have b := rank_positive l y
  cases h : pin i x <;> cases k : pin i y <;> simp [rank,h,k] at e ⊢ <;> omega

theorem run_same {A : Lang (Config I)} {s : Config I → Bool} {d : ℕ}
    {r : Config I → ℕ} (n : ℕ) (l : List I)
    (ok : valid A s d) (keep : respects r A)
    (compat : ∀ x y, r x=r y → s x=true → s y=true → rank l x=rank l y) :
    respects r (Words151.run n A l) := by
  induction l generalizing A s d with
  | nil => exact keep
  | cons i l ih =>
    rw [Words151.run]
    have guard := fun x y e sx sy => pin_same (compat x y e sx sy)
    refine ih (valid_narrow ok (pin i) n) (narrow_same ok keep guard n) ?_
    intro x y e h k
    obtain ⟨sx,px⟩ := Bool.and_eq_true _ _ |>.mp h
    obtain ⟨sy,py⟩ := Bool.and_eq_true _ _ |>.mp k
    have eq := compat x y e sx sy
    simpa [rank,px,py] using eq

theorem word_same {a b : List (Config I)} (e : a.map (rank l)=b.map (rank l)) :
    a ∈ words n l ↔ b ∈ words n l := by
  have keep := run_same n l valid_atom (atom_same (rank l)) (fun _ _ eq _ _ => eq)
  exact ⟨fun h => keep h rfl rfl e,fun h => keep h rfl rfl e.symm⟩

theorem pin_prefix {a : ℕ} (h : a ≤ l.length) :
    passed (fun _ => true) (l.take a) x=true ↔ a < rank l x := by
  have main (l : List I) (a : ℕ) (h : a ≤ l.length) :
      (∀ q ∈ l.take a, x q=false) ↔ a < rank l x := by
    induction l generalizing a with
    | nil =>
      have zero : a=0 := Nat.eq_zero_of_le_zero h
      simp [rank,zero]
    | cons i l ih =>
      cases a with
      | zero => simp [rank_positive]
      | succ a =>
        have p := ih a (by simpa using h)
        cases hi : x i <;> simp [rank,pin,hi,p]
  rw [passed_iff,main l a h]
  simp

theorem plus_top (l : List I) : rank l plus=l.length+1 := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [rank,pin,plus,ih]

theorem full_anchor (all : ∀ i, i ∈ l) (h : rank l plus=rank l x) : x=plus := by
  have a := (pin_prefix (x:=x) (le_refl l.length)).mpr (by rw [←h,plus_top]; omega)
  have b := (passed_iff ..).mp a
  exact funext (fun i => b.2 i (by simpa using all i))

theorem pack_same_oneway (all : ∀ i, i ∈ l) {a b : List (Config I)}
    (e : a.map (rank l)=b.map (rank l)) (ha : a ∈ pack plus (words n l) k) :
    b ∈ pack plus (words n l) k := by
  induction k generalizing a b with
  | zero =>
    obtain rfl := mem_singleton.mp ha
    exact mem_singleton.mpr (List.map_eq_nil.mp e.symm)
  | succ k ih =>
    rw [pack,mem_via] at ha ⊢
    obtain ⟨u,h,v,g,rfl⟩ := ha
    obtain ⟨u',y,v',rfl,eu,ey,ev⟩ := map_cut _ e
    obtain rfl := full_anchor all ey
    exact ⟨u',(word_same eu).mp h,v',ih ev g,rfl⟩

theorem pack_same (all : ∀ i, i ∈ l) {a b : List (Config I)}
    (e : a.map (rank l)=b.map (rank l)) :
    a ∈ pack plus (words n l) k ↔ b ∈ pack plus (words n l) k :=
  ⟨pack_same_oneway all e,pack_same_oneway all e.symm⟩

theorem prefix_fixed (l : List I)
    (fix : ∀ i ∈ l.take (rank l x), x i=y i) : rank l x=rank l y := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have m : i ∈ (i::l).take (rank (i::l) x) := by
      rw [rank]
      split <;> simp
    have h := fix i m
    cases z : x i
    · have hp : pin i x=true := by simp [pin,z]
      have hq : pin i y=true := by simp [pin,←h,z]
      rw [rank,rank,if_pos hp,if_pos hq]
      exact congrArg Nat.succ (ih (fun j hj => fix j (by simp [rank,hp,hj])))
    · simp [rank,pin,←h,z]

theorem later_free (nd : l.Nodup) (hi : i ∈ l.drop (rank l x))
    (fix : ∀ j, j≠i → x j=y j) : rank l x=rank l y := by
  have h : ((l.take (rank l x)) ++ l.drop (rank l x)).Nodup := by simpa
  have dis := (List.nodup_append.mp h).2.2
  apply prefix_fixed
  intro j hj
  exact fix j (fun eq => List.disjoint_left.mp dis hj (eq.symm ▸ hi))

theorem later_flip (nd : l.Nodup) (hi : i ∈ l.drop (rank l x)) :
    rank l x=rank l (changeAt i x) := by
  apply later_free nd hi
  intro j ne
  simp [changeAt,Tile148.flip,mask,ne]

theorem replace_layer (all : ∀ i, i ∈ l) (nd : l.Nodup)
    (hi : i ∈ l.drop (rank l x)) (fix : ∀ j, j≠i → x j=y j)
    (a b : List (Config I)) :
    a ++ x::b ∈ pack plus (words n l) k ↔ a ++ y::b ∈ pack plus (words n l) k :=
  pack_same all (by simp only [List.map_append,List.map_cons,later_free nd hi fix])

section Slab
open Bridge151
variable {X Y : Config (Slab m I)} {C : Finset (Slab m I)} {z : Slab m I}

-- Even for repeated pins, nothing after the first failure can
-- change a decision so long as every inspected coordinate is kept.
def safe (l : List I) (X : Config (Slab m I)) (z : Slab m I) :=
  z.2 ∉ l.take (rank l (slice X z.1))

def allowed (l : List I) (n k : ℕ) (X : Config (Slab m I)) :=
  word X ∈ pack plus (words n l) k

theorem equal_layers (all : ∀ i, i ∈ l) (eq : ∀ t, rank l (slice X t)=rank l (slice Y t)) :
    allowed l n k X ↔ allowed l n k Y := by
  have f : rank l ∘ slice X = rank l ∘ slice Y := funext eq
  apply pack_same all
  rw [word_eq,word_eq,List.map_append,List.map_append,List.map_ofFn,List.map_ofFn,f]

theorem safe_changes (all : ∀ i, i ∈ l)
    (ext : ∀ v, v∉C → X v=Y v) (ok : ∀ v ∈ C, safe l X v) :
    (∀ t, rank l (slice X t)=rank l (slice Y t)) ∧ (allowed l n k X ↔ allowed l n k Y) := by
  have e (t : Fin m) : rank l (slice X t)=rank l (slice Y t) := by
    apply prefix_fixed
    intro i hi
    exact ext (t,i) (fun h => ok _ h hi)
  exact ⟨e,equal_layers all e⟩

theorem safe_invariant (all : ∀ i, i ∈ l)
    (ext : ∀ v, v∉C → X v=Y v) :
    ((∀ v ∈ C, safe l X v) ∧ allowed l n k X) ↔
     ((∀ v ∈ C, safe l Y v) ∧ allowed l n k Y) := by
  have one {U V : Config (Slab m I)} (ex : ∀ v, v∉C → U v=V v)
      (h : (∀ v ∈ C, safe l U v) ∧ allowed l n k U) :
      (∀ v ∈ C, safe l V v) ∧ allowed l n k V := by
    obtain ⟨e,g⟩ := safe_changes (n:=n) (k:=k) all ex h.1
    refine ⟨?_,g.mp h.2⟩
    intro v hv
    unfold safe
    rw [← e]
    exact h.1 v hv
  exact ⟨one ext,one (fun v h => (ext v h).symm)⟩

theorem safe_fill (all : ∀ i, i ∈ l) (X : Config (Slab m I)) (s : Config C) :
    ((∀ v ∈ C, safe l (fill C X s) v) ∧ allowed l n k (fill C X s)) ↔
     ((∀ v ∈ C, safe l X v) ∧ allowed l n k X) :=
  safe_invariant all (fun v h => by simp [fill,h])

theorem unsafe_count (l : List I) (X : Config (Slab m I)) (t : Fin m) :
    (l.take (rank l (slice X t))).toFinset.card ≤ rank l (slice X t) :=
  (List.toFinset_card_le _).trans (by simp)

end Slab

#print axioms map_cut
#print axioms seek_same
#print axioms narrow_same
#print axioms run_same
#print axioms word_same
#print axioms pin_prefix
#print axioms full_anchor
#print axioms pack_same
#print axioms prefix_fixed
#print axioms later_free
#print axioms later_flip
#print axioms replace_layer
#print axioms equal_layers
#print axioms safe_changes
#print axioms safe_invariant
#print axioms safe_fill
#print axioms unsafe_count
end Words151Rank
