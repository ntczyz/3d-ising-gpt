import Switch.Torus

open Cubic Cubic.Switch Finset
noncomputable section
namespace Rev229

variable {I J : Type}

def pulled (e : I → J) (σ : J → Bool) : I → Bool := fun v => σ (e v)

def trade (e : I → J) (p : (J → Bool) × (I → Bool)) :
    (J → Bool) × (I → Bool) := by
  classical
  exact (fun w => if h : ∃ x, e x = w then p.2 h.choose else p.1 w, pulled e p.1)

theorem tradeAt {e : I → J} (he : Function.Injective e)
    (p : (J → Bool) × (I → Bool)) (v : I) : (trade e p).1 (e v) = p.2 v := by
  classical
  have a : ∃ x, e x = e v := ⟨v,rfl⟩
  simp only [trade,dif_pos a,he a.choose_spec]

theorem tradeTwice {e : I → J} (he : Function.Injective e) : Function.Involutive (trade e) := by
  classical
  intro p
  apply Prod.ext
  · funext w
    by_cases a : ∃ x, e x = w
    · obtain ⟨x,rfl⟩ := a
      exact tradeAt he (trade e p) x
    · simp only [trade,dif_neg a]
  · funext x
    exact tradeAt he p x

theorem cancelFibre [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : I → J) (he : Function.Injective e) (f g : (I → Bool) → ℝ) :
    (∑ σ : J → Bool, f (pulled e σ)) * (∑ τ : I → Bool, g τ) =
    (∑ τ : I → Bool, f τ) * (∑ σ : J → Bool, g (pulled e σ)) := by
  let U (p : (J → Bool) × (I → Bool)) := f (pulled e p.1) * g p.2
  let V (p : (J → Bool) × (I → Bool)) := f p.2 * g (pulled e p.1)
  have c : (∑ p, U p) = ∑ p, V p := by
    apply Fintype.sum_equiv (tradeTwice he).toPerm
    intro p
    change U p = f (pulled e p.1) * g (pulled e (trade e p).1)
    have v : pulled e (trade e p).1 = p.2 := funext (tradeAt he p)
    rw [v]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at c
  simpa only [U,V,←mul_sum,←sum_mul] using c

#print axioms tradeAt
#print axioms tradeTwice
#print axioms cancelFibre

end Rev229
