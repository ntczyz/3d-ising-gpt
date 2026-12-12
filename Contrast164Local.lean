import Contrast164Square
import Contrast164Pack
open Tile148 Finset Real Matrix Classical
open scoped BigOperators
noncomputable section
namespace Contrast164
variable {I O J E F : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype J] [Fintype E] [Fintype F]

def mark (g : Site → Site) (f : I → Site) (v : Site) := ∃ i, v=g (f i)

def place (f : I → Site) (c : Config Site) (x y : Config I) (v : Site) :=
  if p : mark left f v then x p.choose
  else if q : mark right f v then y q.choose else c v

def allowed (A : E → Site × Site) := ∀ e, (A e).1=(A e).2 ∨ near (A e).1 (A e).2

def localProd (f : I → Site) (c : Config Site) (A : E → Site × Site)
    (w : E → Bool → Bool → ℝ) (x y : Config I) :=
  ∏ e, w e (place f c x y (A e).1) (place f c x y (A e).2)

theorem excludes {f : I → Site} {u v : Site} (h : u=v ∨ near u v)
    (p : mark left f u) : ¬ mark right f v := by
  obtain ⟨i,rfl⟩ := p
  rintro ⟨j,rfl⟩
  exact no_cross _ _ h

theorem split_local (f : I → Site) (c : Config Site) {A : E → Site × Site}
    (h : allowed A) (w : E → Bool → Bool → ℝ) :
    ∃ P Q : Config I → ℝ, ∀ x y, localProd f c A w x y = P x * Q y := by
  let go (e : E) := mark left f (A e).1 ∨ mark left f (A e).2
  let t (x y : Config I) (e : E) := w e (place f c x y (A e).1) (place f c x y (A e).2)
  let o : Config I := fun _ => false
  refine ⟨fun x => ∏ e, if go e then t x o e else 1,
          fun y => ∏ e, if go e then 1 else t o y e,?_⟩
  intro x y
  rw [←prod_mul_distrib]
  apply prod_congr rfl
  intro e _
  have l (v : Site) (m : ¬ mark left f v) : place f c x y v=place f c o y v := by
    simp [place,m]
  have r (v : Site) (m : ¬ mark right f v) : place f c x y v=place f c x o v := by
    simp [place,m]
  by_cases p : go e
  · have z : ¬ mark right f (A e).1 ∧ ¬ mark right f (A e).2 := by
      rcases p with a|b
      · exact ⟨excludes (Or.inl rfl) a,excludes (h e) a⟩
      · have k : (A e).2=(A e).1 ∨ near (A e).2 (A e).1 := by
          have g := h e
          unfold near at g ⊢
          rcases g with m|m
          · exact Or.inl m.symm
          · right;omega
        exact ⟨excludes k b,excludes (Or.inl rfl) b⟩
    rw [if_pos p,if_pos p,mul_one,r _ z.1,r _ z.2]
  · have z := not_or.mp p
    rw [if_neg p,if_neg p,one_mul,l _ z.1,l _ z.2]

theorem local_bound {K : ℝ} (hk : K ≠ 0)
    (f : I → Site) (c : Config Site) {A : E → Site × Site} {B : F → Site × Site}
    (ha : allowed A) (hb : allowed B) (w : E → Bool → Bool → ℝ)
    (nz : ∀ x y, localProd f c A w x y ≠ 0)
    (u : Config I → Config I → O → ℝ) (s : (I → Quad) → Config O)
    (v : J → F → Bool → Bool → ℝ)
    (e : ∀ x y, localProd f c A w x y * packed K x y (u x y) s =
      ∑ j, localProd f c B (v j) x y) :
    2^Fintype.card I ≤ Fintype.card J := by
  obtain ⟨P,Q,p⟩ := split_local f c ha w
  choose L R r using fun j => split_local f c hb (v j)
  apply factor_bound (square_nz hk)
    (Matrix.of fun x j => L j x / P x) (Matrix.of fun j y => R j y / Q y)
  ext x y
  have g := e x y
  simp only [r,p,packed_eq] at g
  simp only [Matrix.mul_apply,Matrix.of_apply,div_mul_div_comm,←Finset.sum_div]
  rw [←g]
  exact mul_div_cancel_left₀ _ (by rw [←p];exact nz x y)

#print axioms excludes
#print axioms split_local
#print axioms local_bound
end Contrast164
