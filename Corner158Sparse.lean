import Corner158Invert
open Finset Tile148 Mirror150 Bridge155 Corner155 Corner156 Corner157 Flip155
open scoped Matrix BigOperators
noncomputable section
namespace Corner158Slice
variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {t : ℝ}
local notation "U" => Config I
local notation "L" => Line (Config I)

theorem visible_diag [Nonempty I] (ht : 0<t) (lt : t<1) (c : U) : visible t c c c := by
  have p : V t (opp c) c<V t c c := by
    have a (i : I) : 0<edge t (opp c i) (c i) := by
      cases f : c i <;> norm_num [edge,opp,spin,f] <;> linarith
    have b (i : I) : edge t (opp c i) (c i)<edge t (c i) (c i) := by
      cases f : c i <;> norm_num [edge,opp,spin,f] <;> linarith
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    exact prod_lt_prod (fun j _ => a j) (fun j _ => (b j).le)
      ⟨i,mem_univ i,b i⟩
  exact (mul_self_lt_mul_self ((Bridge157.ready ht lt (∅ : Finset (I×I))).v (opp c) c).le p).ne'

def sparse (t : ℝ) (F : Finset (I×I)) (c : U) (Z : Sq (L (n+1))) : Sq (L n) :=
  fun u v => extract t F c Z (Fin.cons c u) (Fin.cons c v)

theorem sparse_read [Nonempty I] (ht : 0<t) (lt : t<1) (F : Finset (I×I)) (c : U)
    (s : ℝ) (n : ℕ) :
    sparse t F c (Corner156.fold (dressed t F c (n+1)) s) =
      Bridge157.cut (square (Pauli149.plane t F) (V t) (n+1)) c c := by
  ext u v
  exact readable ht lt F s u v (visible_diag ht lt c)

theorem sparse_recover [Nonempty I] (ht : 0<t) (lt : t<1) (F : Finset (I×I)) (c : U)
    (s : ℝ) (n : ℕ) :
    evolve t F (undo t F c c (sparse t F c (Corner156.fold (dressed t F c (n+1)) s))) =
      square (Pauli149.plane t F) (V t) (n+1) := by
  rw [sparse_read ht lt]
  exact one_block ht lt F c c n

#print axioms visible_diag
#print axioms sparse_read
#print axioms sparse_recover
end Corner158Slice
