import Bridge151Budget
open scoped BigOperators
open Finset Tile148 Pauli149 Mirror150 Return150 Budget151 Real
noncomputable section
namespace Bridge151.Square

abbrev Plane (W : ℕ) := Fin W × Fin W
variable {W : ℕ}

def pos (p : Plane W) := (p.1.val,p.2.val)
def step (p q : Plane W) :=
  (q.1.val=p.1.val+1 ∧ q.2=p.2) ∨ (q.1=p.1 ∧ q.2.val=p.2.val+1)

def edges (W : ℕ) : Finset (Plane W × Plane W) := by
  classical
  exact univ.filter (fun e => step e.1 e.2)

theorem positions : Function.Injective (pos (W:=W)) := by
  intro a b h
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

theorem adjacent : adjacency pos (edges W) := by
  classical
  intro e he
  have h := (mem_filter.mp he).2
  change step e.1 e.2 at h
  refine ⟨?_,?_⟩
  · intro eq
    rw [eq] at h
    unfold step at h
    omega
  · unfold step at h
    simp only [near,pos]
    omega

def tag (i : Plane W) (e : Plane W × Plane W) :=
  (decide (e.1=i),decide (e.1.1=e.2.1))

theorem incident (i : Plane W) (e : Plane W × Plane W)
    (he : e ∈ Pauli149.cut (mask {i}) (edges W)) :
    step e.1 e.2 ∧ (e.1=i ∨ e.2=i) := by
  classical
  obtain ⟨a,b⟩ := mem_filter.mp he
  refine ⟨(mem_filter.mp a).2,?_⟩
  by_contra h
  push_neg at h
  simp [mask,h.1,h.2] at b

theorem unique_step (p q y z : Plane W) (a : step p q) (b : step y z)
    (same : p.1=q.1 ↔ y.1=z.1) (one : p=y ∨ q=z) : (p,q)=(y,z) := by
  unfold step at a b
  rcases one with h|h
  · subst y
    refine Prod.ext rfl ?_
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
  · subst z
    refine Prod.ext ?_ rfl
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega

theorem four (i : Plane W) : degree (edges W) i ≤ 4 := by
  let cutset := Pauli149.cut (mask {i}) (edges W)
  have h : cutset.card ≤ (univ : Finset (Bool × Bool)).card := by
    refine le_trans ?_ (card_le_card (subset_univ (cutset.image (tag i))))
    refine le_of_eq (card_image_iff.mpr ?_).symm

    intro e he f hf eq
    obtain ⟨a,ha⟩ := incident i e he
    obtain ⟨b,hb⟩ := incident i f hf
    have h0 : e.1=i ↔ f.1=i := by simpa [tag] using congrArg Prod.fst eq
    have h1 : e.1.1=e.2.1 ↔ f.1.1=f.2.1 := by simpa [tag] using congrArg Prod.snd eq
    have h2 : e.1=f.1 ∨ e.2=f.2 := by
      by_cases u : e.1=i
      · exact .inl (u.trans (h0.mp u).symm)
      · exact .inr ((ha.resolve_left u).trans (hb.resolve_left (mt h0.mpr u)).symm)
    exact unique_step _ _ _ _ a b h1 h2
  simpa [degree,cutset] using h

theorem size : (Fintype.card (Plane W) : ℝ) = (W:ℝ)^2 := by
  simp [Plane,pow_two]

theorem local_square (K t : ℝ) (hk : 0≤K) (ht : 0<t) (lt : t<1)
    (hc : compatible (exp K) t) (W r : ℕ) (hw : 1≤W) (hr : 1≤r)
    (l : List (Plane W)) (all : ∀ i, i∈l) (nd : l.Nodup) :
    ∃ z, IsRoot (T t (exp K) (edges W)) l 2 z ∧
      (∀ w, IsRoot (T t (exp K) (edges W)) l 2 w → w=z) ∧
    ∀ (k : ℕ) (D : Region (Plane W)) (g : Test (Plane W)),
      (∀ m, Local pos r (D m) (g m)) → (∀ m x, ∀ i ∈ D m, |g m x i|≤1) →
      |Budget151.interior (C:=Color r) 2 l k (T t (exp K) (edges W)) z W
        (sums K t ht lt (edges W) pos D g)| ≤
        (1+((r+1:ℕ):ℝ)^3 * log (2 * (1 + exp (12*K))))/W :=
  two_step_local K t hk ht lt hc (edges W) four l all nd W (by exact_mod_cast hw)
    size.le positions adjacent hr

#print axioms adjacent
#print axioms four
#print axioms local_square
end Bridge151.Square
