import Gate165Network
open Gate165 Finset Classical
open scoped BigOperators
noncomputable section
namespace Path172

variable {V E : Type} (l r : E → V)

/-- Undirected reachability, allowing loops and distinct parallel edges. -/
inductive Reach (a : V) : V → Prop where
  | refl : Reach a a
  | step {b c : V} (h : Reach a b) (e : E)
      (he : (l e=b ∧ r e=c) ∨ (r e=b ∧ l e=c)) : Reach a c

variable [Fintype E]
def cut (x : State V) (e : E) := xor (x (l e)) (x (r e))
def realizes (f : State V → ℝ) :=
  ∃ t : State E, ∀ x : State V,
    (∏ e, if t e then spin (cut l r x e) else 1) = f x

theorem unit : realizes l r (fun _ => 1) := by
  exact ⟨fun _ => false, by simp⟩

theorem combine {f g : State V → ℝ} (hf : realizes l r f) (hg : realizes l r g) :
    realizes l r (fun x => f x * g x) := by
  obtain ⟨s,hs⟩ := hf
  obtain ⟨t,ht⟩ := hg
  refine ⟨xorState s t, fun x => ?_⟩
  change _ = f x * g x
  rw [← hs,← ht,← prod_mul_distrib]
  apply prod_congr rfl
  intro e _
  unfold xorState
  cases s e <;> cases t e <;> simp [← sq,spin_sq]

theorem path {a b : V} (h : Reach l r a b) :
    realizes l r (fun x => spin (x a) * spin (x b)) := by
  induction h with
  | refl => simpa only [← sq,spin_sq] using unit l r
  | @step b c _ e he ih =>
    have edge : realizes l r (fun x => spin (x b) * spin (x c)) := by
      refine ⟨fun i => decide (i=e), fun x => ?_⟩
      rw [prod_eq_single e]
      · rcases he with ⟨u,v⟩|⟨u,v⟩ <;> simp [cut,spin_xor,u,v,mul_comm]
      · intro i _ hi
        simp [hi]
      · simp
    have t := combine l r ih edge
    have u (x : State V) : spin (x a) * spin (x b) * (spin (x b) * spin (x c)) =
        spin (x a) * spin (x c) := by
      rw [mul_assoc,← mul_assoc (spin (x b)),← sq,spin_sq,one_mul]
    simp only [u] at t
    exact t

variable [Fintype V] [LinearOrder V]
theorem even_boundary (a : V) (h : ∀ v, Reach l r a v)
    (k : State V) (hk : Even (occupied k).card) :
    ∃ s : Finset E, ∀ x : State V,
      (∏ e ∈ s, spin (x (l e)) * spin (x (r e))) = chi x k := by
  have aux (S : Finset V) :
      realizes l r (fun x => ∏ v ∈ S, spin (x a) * spin (x v)) := by
    induction S using Finset.induction_on with
    | empty => simpa using unit l r
    | @insert b S hb ih =>
      simp only [prod_insert hb]
      exact combine l r (path l r (h b)) ih
  obtain ⟨t,ht⟩ := aux (occupied k)
  refine ⟨univ.filter (fun e => t e=true), fun x => ?_⟩
  rw [prod_filter]
  simp only [cut,spin_xor] at ht
  rw [ht,prod_mul_distrib,prod_const]
  obtain ⟨n,hn⟩ := hk
  rw [hn,←two_mul,pow_mul,spin_sq,one_pow,one_mul]
  rfl

#print axioms even_boundary
end Path172

