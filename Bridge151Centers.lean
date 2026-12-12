import Bridge151Field
open scoped BigOperators Matrix
open Words151 Pauli149 Tile148 Local151 Finset Real
noncomputable section
namespace Bridge151
variable {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}

def horizontal (E : Finset (I × I)) (C : Finset (Slab m I)) :=
  ∀ k : Fin m, ∀ e ∈ E, (k,e.1) ∈ C → (k,e.2) ∉ C

def vertical (C : Finset (Slab m I)) :=
  ∀ k l : Fin m, ∀ i : I, k.val+1=l.val → (k,i) ∈ C → (l,i) ∉ C

theorem arrival_inside {C : Finset (Slab m I)} {j : Fin (m+1)} {i : I}
    (h : inside C (arrival m j i)) : ∃ k : Fin m, k.val=j.val ∧ (k,i) ∈ C := by
  obtain ⟨x,hx⟩ := h
  unfold arrival at hx
  split at hx
  · rename_i u
    exact ⟨⟨j.val,u⟩,rfl,(Option.some.inj hx).symm ▸ x.property⟩
  contradiction

theorem departure_inside {C : Finset (Slab m I)} {j : Fin (m+1)} {i : I}
    (h : inside C (departure m j i)) : ∃ k : Fin m, k.val+1=j.val ∧ (k,i) ∈ C := by
  obtain ⟨x,hx⟩ := h
  unfold departure at hx
  split at hx
  · rename_i u
    exact ⟨⟨j.val-1,by omega⟩,by dsimp; omega,(Option.some.inj hx).symm ▸ x.property⟩
  contradiction

theorem independent_set (t q : ℝ) (ht : 0<t) (lt : t<1) (hq : 0<q)
    {E : Finset (I × I)} {C : Finset (Slab m I)}
    (h : horizontal E C) (v : vertical C) : separate (slabGraph t q ht lt hq E m) C := by
  rintro ⟨j,i|e⟩ a b
  · obtain ⟨k,hk,u⟩ := departure_inside (j:=j) (i:=i) a
    obtain ⟨l,hl,w⟩ := arrival_inside (j:=j) (i:=i) b
    exact v k l i (hk.trans hl.symm) u w
  · obtain ⟨k,hk,u⟩ := arrival_inside (j:=j) (i:=e.val.1) a
    obtain ⟨l,hl,w⟩ := arrival_inside (j:=j) (i:=e.val.2) b
    have s : k=l := Fin.ext (hk.trans hl.symm)
    subst l
    exact h k _ e.property u w

-- The first free layer has list index zero. The terminal + is not a free bit.
def extract (m : ℕ) (w : List (Config I)) : Config (Slab m I) :=
  fun z => if h : z.1.val < w.length then w.get ⟨z.1.val,h⟩ z.2 else false

theorem extract_word (x : Config (Slab m I)) : extract m (word x) = x := by
  funext z
  have h : z.1.val < (List.ofFn (arrive x)).length := by
    rw [List.length_ofFn]; exact Nat.lt_succ_of_lt z.1.isLt
  rw [extract,word,dif_pos h,List.get_ofFn]
  exact congrFun (arrive_cast x z.1) z.2

def observation {A : Type*} [Fintype A] (K : ℝ) (G : Graph (Slab m I) A)
    (C : Finset (Slab m I)) (g : Config (Slab m I) → C → ℝ)
    (w : List (Config I)) :=
  let x := extract m w
  ∑ i : C, ((spin (x i.val) - tanh (K * ∑ e, neighbor G x i.val e))/2) * g x i

theorem physical_group (K t : ℝ) (ht : 0<t) (lt : t<1) (hc : compatible (exp K) t)
    (E : Finset (I × I)) (m : ℕ) (C : Finset (Slab m I))
    (h : horizontal E C) (v : vertical C)
    (g : Config (Slab m I) → C → ℝ) (ext : External C g) (hg : ∀ x i, |g x i|≤1)
    {u : ℝ} (hu : |u|≤1) :
    let G := slabGraph t (exp K) ht lt (exp_pos _) E m
    (∑ w ∈ bridges plus m,
       productPath (T t (exp K) E) plus w * exp (u*observation K G C g w - u^2*(C.card:ℝ))) ≤
    ∑ w ∈ bridges plus m, productPath (T t (exp K) E) plus w := by
  intro G
  refine bridge_group t (exp K) ht lt (exp_pos _) E m C
    (independent_set _ _ _ _ _ h v) g ext hg (observation K G C g) (fun _ => C.card)
    ?_ (fun _ => rfl) hu
  intro x
  simp only [observation,extract_word,G,total_field (slab_ising K t ht lt hc E m)]

#print axioms independent_set
#print axioms extract_word
#print axioms physical_group
end Bridge151
