import Corner155Strong
import Words155Reflection
open Finset Mirror150 Bridge155 Tile148 Pauli149 Contact154
open scoped Matrix BigOperators
noncomputable section
namespace Corner155
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {t α : ℝ} {r n : ℕ}
local notation "U" => Config I

theorem end_good (ht : 0<t) (lt : t<1) (F : Finset (I×I)) {h : Line U r → ℝ}
    (p : Words155.PF (plane t F) (V t) r h α) :
    Good (X:=U) PUnit.{u+1} r (fun _ _ => h) := by
  constructor
  · intro k e
    subst r
    exact single _ (Words155.even_spd ht lt F p)
  · intro k e
    subst r
    exact fun c => single _ (Words155.odd_spd ht lt F p c)

theorem end_full (ht : 0<t) (lt : t<1) (F : Finset (I×I)) {h : Line U (n+1) → ℝ}
    (p : Words155.PF (plane t F) (V t) (n+1) h α) (s : U) :
    Full (fun a b => tri (plane t F) (V t) s n a b h) :=
  lower_full (data ht lt F) h (end_good ht lt F p) s

#print axioms end_good
#print axioms end_full
end Corner155
