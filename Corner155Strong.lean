import Corner155Good
import Bridge155Full
import Corner155NoRule
import Words155Cone
open Finset Mirror150 Bridge155 Tile148 Pauli149 Contact154
open scoped Matrix BigOperators
noncomputable section
namespace Corner155
universe u
variable {X Y : Type u} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y]
variable {D : X → ℝ} {V : Sq X} {n : ℕ}

theorem single (H : Sq X) (p : Words155.SPD H) [Unique Y] :
    Words155.SPD (fun i j : X × Y => H i.1 j.1) := by
  let e : X × Y ≃ X := ⟨Prod.fst,fun x => (x,default),
    fun _ => Prod.ext rfl (Subsingleton.elim _ _),fun _ => rfl⟩
  exact reindex p e

theorem lower_full (d : Data D V) (h : Line X (n+1) → ℝ)
    (p : Good (X:=X) PUnit.{u+1} (n+1) (fun _ _ => h)) (s : X) :
    Full (fun a b => tri D V s n a b h) := by
  have vf : Full V := by
    intro v e i
    have f : Words155.back V v=0 := by
      funext x
      rw [Words155.back_apply]
      refine Eq.trans (sum_congr rfl (fun y _ => ?_)) (e x)
      rw [d.sym y x]
    exact congrFun (d.ok.inj v f) i
  exact forget (tri_full D V vf (fun x => (d.ok.d x).ne') (fun i j => (d.ok.v i j).ne')
    (Good (X:=X)) good_one (good_two d) (step d) _ p) s

variable {I : Type u} [Fintype I] [DecidableEq I] {H : ℕ}
local notation "U" => Config I

set_option maxHeartbeats 500000 in
theorem main_eigen {t α : ℝ} {F : Finset (I×I)} {h : Line U (H+2) → ℝ}
    (p : Words155.PF (plane t F) (Tile148.V t) (H+2) h α) :
    Channel154.transfer (Tile148.V t) (Channel154.attach t F (slab H F) (face H)) *ᵥ
      Function.uncurry (readEnd h) =
      (((2:ℝ)^Fintype.card I)^(H+1) * α) • Function.uncurry (readEnd h) := by
  funext a
  obtain ⟨b,x⟩ := a
  obtain ⟨u,rfl⟩ := (stackEquiv I H).surjective x
  change (∑ q : U × Config (Site I H),Tile148.V t b q.1 *
    Channel154.attach t F (slab H F) (face H) q.1 (stack u) q.2 * readEnd h q.1 q.2) =
    (((2:ℝ)^Fintype.card I)^(H+1) * α) * h (Fin.cons b u)
  rw [mul_assoc _ α,←p.eigen,line_sum,Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  rw [←Equiv.sum_comp (stackEquiv I H),mul_sum]
  refine sum_congr rfl (fun a _ => ?_)
  change Tile148.V t b j * Channel154.attach t F (slab H F) (face H) j (stack u) (stack a) *
    h (Fin.cons j a) = _
  rw [attach_row]
  simp only [Words155.strip,Fin.cons_zero,Fin.tail_cons]
  ring

#print axioms lower_full
#print axioms main_eigen
end Corner155
