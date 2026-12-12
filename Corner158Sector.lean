import Corner158Block
import Bridge158Count
open Finset Tile148 Mirror150 Bridge155 Corner156 Flip158 Bridge158
open scoped Matrix BigOperators
noncomputable section
namespace Corner158
variable {n : ℕ} {t α : ℝ}

def sector (c : U) (n : ℕ) := univ.filter (fun w : L n => eigen (A c) w=A c)

theorem sector_mem (c : U) (w : L n) : w ∈ sector c n ↔ eigen (A c) w=A c := by
  simp [sector]

theorem sector_size (c : U) (n : ℕ) :
    (sector c n).card=(2*n+1).choose n := by
  have a : A c=1 ∨ A c= -1 := by
    cases h : c false <;> cases z : c true <;> norm_num [A,h,z,spin]
  rcases a with a|a
  · have f : sector c n=labels 1 n n := by
      have e : level n n=1 := by unfold level; ring
      simp [sector,labels,a,e]
    rw [f,count_valid (by norm_num) n n (by ring)]
  · have f : sector c n=labels (-1) n (n+1) := by
      have e : level n (n+1)= -1 := by unfold level; push_cast; ring
      simp [sector,labels,a,e]
    rw [f,count_valid (by norm_num) n (n+1) (by rw [pow_succ'])]
    simpa [show 2*n+1-n=n+1 by omega] using
      Nat.choose_symm (show n≤2*n+1 from by omega)

def block (t : ℝ) (c : U) (n : ℕ) : Sq (sector c n) :=
  fun w v => rep (dressed t F c n) w.val v.val

def restrict (c : U) (h : L n → ℝ) : (sector c n) → ℝ :=
  fun w => (back n *ᵥ h) w.val

theorem principal (ht : 0<t) (lt : t<1) (c : U) {h : L n → ℝ}
    (p : Words155.Pair (dressed t F c n) h α) :
    restrict c h ≠ 0 ∧ block t c n *ᵥ restrict c h=α • restrict c h := by
  have z (w : L n) (e : w ∉ sector c n) : (back n *ᵥ h) w=0 :=
    support ht lt c p w ((sector_mem _ _).not.mp e)
  constructor
  · intro b
    have e : back n *ᵥ h=0 := by
      funext w
      by_cases e : w∈sector c n
      · exact congrFun b ⟨w,e⟩
      · exact z w e
    have r := restore n h
    rw [e,Matrix.mulVec_zero] at r
    exact (p.pos (fixed c n)).ne (congrFun r (fixed c n))
  · funext w
    have k := lift (dressed t F c n) h
    have a : dressed t F c n *ᵥ h=α • h := funext p.eigen
    rw [a,Matrix.mulVec_smul] at k
    refine Eq.trans ?_ (congrFun k w.val)
    let f : L n → ℝ := fun x => rep (dressed t F c n) w.val x * (back n *ᵥ h) x
    change (∑ x : sector c n, f x.val) = ∑ x,f x
    rw [←Finset.sum_subtype (sector c n) (fun _ => Iff.rfl) f]
    refine sum_subset (subset_univ _) (fun x _ b => ?_)
    change rep (dressed t F c n) w.val x * (back n *ᵥ h) x = 0
    rw [z _ b,mul_zero]

#print axioms sector_size
#print axioms principal
end Corner158
