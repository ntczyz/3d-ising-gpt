import Corner155Shell
import Words155Physical
import Bridge155Beam
open Finset Mirror150 Bridge155 Flip155 Tile148 Pauli149
open Words155 (SPD)
open scoped Matrix BigOperators
noncomputable section
namespace Corner155
universe u
variable {X Y : Type u} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y]
variable {D : X → ℝ} {V : Sq X} {r n : ℕ}

def Good (Y : Type u) [Fintype Y] [DecidableEq Y] (r : ℕ) (h : Halo X Y r) : Prop :=
  (∀ n (e : r=2*n),SPD (evenMat (n:=n) (e ▸ h))) ∧
  (∀ n (e : r=2*n+1) c,SPD (oddMat (n:=n) (e ▸ h) c))

theorem step (d : Data D V) (h : Halo X Y (r+2)) (p : Good Y (r+2) h) :
    Good (X × Y) r (shell D V h) := by
  constructor
  · intro k e
    subst r
    exact peel_even d h (p.1 (k+1) rfl)
  · intro k e
    subst r
    exact peel_odd d h (p.2 (k+1) rfl)

theorem good_one (h : Halo X Y 1) (p : Good Y 1 h) (s : X) :
    Full (fun i j : Y => h i j (fun _ => s)) := by
  let e : Y ≃ (Line X 0 × Y) :=
    ⟨fun y => (Fin.elim0,y),Prod.snd,fun _ => rfl,fun a => by
      exact Prod.ext (Subsingleton.elim _ _) rfl⟩
  exact full (reindex (p.2 0 rfl s) e)

theorem good_two (d : Data D V) (h : Halo X Y 2) (p : Good Y 2 h) :
    Full (fun i j : X × Y => V i.1 j.1 * h i.2 j.2
      (corn i.1 (fun k : Fin 0 => k.elim0) j.1)) := by
  let e : (X × Y) ≃ (Line X 1 × Y) :=
    ⟨fun i => (fun _ => i.1,i.2),fun a => (a.1 0,a.2),fun _ => rfl,fun a => by
      exact Prod.ext (funext (fun k => congrArg a.1 (Subsingleton.elim 0 k))) rfl⟩
  obtain ⟨G,hG,g⟩ := d.gram
  exact full (schur (reindex (p.1 1 rfl) e) Prod.fst G hG g)

theorem data {I : Type u} [Fintype I] [DecidableEq I] {t : ℝ}
    (ht : 0<t) (lt : t<1) (F : Finset (I×I)) : Data (plane t F) (Tile148.V t) := by
  have ok := Words155.physical ht lt F
  have sym : ∀ i j : Config I, Tile148.V t i j=Tile148.V t j i :=
    fun i j => congrArg (fun M : Sq (Config I) => M j i) (V_symm t)
  refine ⟨ok,sym,⟨_,vertical_pos _ (Real.sqrt_pos.2 ht) ?_,Words155.gram ht⟩,beam_full ?_⟩
  · nlinarith only [Real.sq_sqrt ht.le,lt]
  · intro v e i
    have a : Words155.back (Tile148.V t) v=0 := by
      funext x
      refine Eq.trans (sum_congr rfl (fun y _ => ?_)) (e x)
      rw [sym]; rfl
    exact congrFun (ok.inj v a) i

#print axioms step
#print axioms good_one
#print axioms good_two
#print axioms data
end Corner155
