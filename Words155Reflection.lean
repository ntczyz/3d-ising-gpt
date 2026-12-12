import Words155Action
import Words155Physical

/-! Strict reflection positivity of a homogeneous strip's right Perron state.
All lengths include the empty side. -/
open Finset Mirror150 Bridge155 Flip155
open scoped Matrix BigOperators
noncomputable section
namespace Words155
variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
variable {D : X → ℝ} {V G : Sq X} {n : ℕ} {α : ℝ}
local notation "L" => Line X

theorem pair_eigen {M : Sq X} {h : X → ℝ} (p : Pair M h α) :
    M *ᵥ h = α • h := funext p.eigen

theorem empty_spd {H : Sq (L 0)} (hp : ∀ i j,0<H i j) : SPD H := by
  constructor
  · ext i j
    rw [Matrix.transpose_apply,Subsingleton.elim i j]
  · intro v hv
    have nz : v default≠0 := by
      intro e
      exact hv (funext (fun i => by rw [Subsingleton.elim i default]; exact e))
    simp [form,Matrix.mulVec,Matrix.dotProduct]
    nlinarith only [mul_pos (hp default default) (sq_pos_of_ne_zero nz)]

theorem even_pf (ok : Valid D V) (sym : ∀ i j,V i j=V j i)
    (g : ∀ i j,V i j = ∑ k,G k i * G k j)
    (dualG : ∀ i,∃ f : X → ℝ,∀ j, (∑ k,f k * G k j) = if i=j then 1 else 0)
    {h : L (2*n) → ℝ} (p : PF D V (2*n) h α) :
    SPD (fun x y : L n => h (duo x y)) := by
  cases n with
  | zero => exact empty_spd (fun _ _ => Pair.pos p _)
  | succ n =>
    have q : Pair (strip D V (2*(n+1))) h α := p
    obtain ⟨f,t,k⟩ := approximate q (strip_pos D V ok _)
      (C:=fun z => PSD (evenView z))
      psd_one (fun _ a _ b => a.scale b.le)
      (fun z a => by dsimp only; rw [even_action sym g];exact evenMap_psd a)
    have a : PSD (evenView h) :=
      psd_limit (f:=fun i => evenView (f i)) t (fun _ _ => k _)
    have e : evenMap D V G n (evenView h)=α • evenView h := by
      rw [←even_action sym g,pair_eigen q]
      rfl
    have b := turn_spd (even_strict ok dualG a (fun _ _ => q.pos _) e)
    simpa only [evenView,turn_turn] using b

theorem odd_pf (ok : Valid D V) (sym : ∀ i j,V i j=V j i)
    {h : L (2*n+1) → ℝ} (p : PF D V (2*n+1) h α) (c : X) :
    SPD (fun x y : L n => h (zip x c y)) := by
  have q : Pair (strip D V (2*n+1)) h α := p
  obtain ⟨f,t,k⟩ := approximate q (strip_pos D V ok _)
    (C:=fun z => ∀ b,PSD (oddView z b))
    (fun _ => psd_one) (fun _ a _ b i => (a i).scale b.le)
    (fun z a i => by rw [odd_action sym];exact oddMap_psd ok a i)
  have a (i : X) : PSD (oddView h i) :=
    psd_limit (f:=fun r => oddView (f r) i) (fun r => t r i) (fun _ _ => k _)
  have e (i : X) : oddMap D V n (oddView h) i=α • oddView h i := by
    rw [←odd_action sym,pair_eigen q]
    rfl
  have b := turn_spd (odd_strict ok q.ap a (fun _ _ _ => q.pos _) e c)
  simpa only [oddView,turn_turn] using b

open Tile148 Pauli149
variable {I : Type*} [Fintype I] [DecidableEq I] {t : ℝ}

theorem v_exchange (t : ℝ) (a b : Config I) : Tile148.V t a b=Tile148.V t b a :=
  congrArg (fun M : Sq (Config I) => M b a) (V_symm t)

theorem even_spd (ht : 0<t) (lt : t<1) (E : Finset (I×I))
    {h : Line (Config I) (2*n) → ℝ} (p : PF (plane t E) (Tile148.V t) (2*n) h α) :
    SPD (fun x y : Line (Config I) n => h (duo x y)) := by
  refine even_pf (G:=Tile148.V (Real.sqrt t)) (physical ht lt E) (v_exchange t) ?_
    (dual (Real.sqrt_pos.mpr ht)) p
  intro i j
  rw [gram ht]
  exact sum_congr rfl (fun k _ => by rw [v_exchange _ i k,v_exchange _ j k])

theorem odd_spd (ht : 0<t) (lt : t<1) (E : Finset (I×I))
    {h : Line (Config I) (2*n+1) → ℝ} (p : PF (plane t E) (Tile148.V t) (2*n+1) h α)
    (c : Config I) :
    SPD (fun x y : Line (Config I) n => h (zip x c y)) :=
  odd_pf (physical ht lt E) (v_exchange t) p c

#print axioms even_pf
#print axioms odd_pf
#print axioms even_spd
#print axioms odd_spd
end Words155
