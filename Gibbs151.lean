import Volume151
import Bridge151Field
open Finset Mirror150 Return150 Tile148 Pauli149 Words151 Real IsingPair150
open scoped BigOperators Matrix
noncomputable section
namespace Budget151
open Bridge151
variable {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C]

/-- A local observable is read only outside its color class. The list encodes a
    physical bridge and includes its last, fixed, all-positive layer. -/
def Colored (K t : ℝ) (ht : 0<t) (lt : t<1) (E : Finset (I × I))
    (F N : C → Track I → ℝ) :=
  ∀ c m,
    let G := slabGraph t (exp K) ht lt (exp_pos _) E m
    ∃ (sites : Finset (Slab m I)) (g : Config (Slab m I) → sites → ℝ),
      separate G sites ∧ External sites g ∧ (∀ x i, |g x i|≤1) ∧
      (∀ x : Config (Slab m I),
        F c (word x) =
          ∑ i : sites, ((spin (x i.val) - tanh (K * ∑ e, neighbor G x i.val e))/2) * g x i)
      ∧ ∀ x : Config (Slab m I), N c (word x) = sites.card

theorem to_bound (K t : ℝ) (ht : 0<t) (lt : t<1) (hc : compatible (exp K) t)
    (E : Finset (I × I)) (F N : C → Track I → ℝ)
    (g : Colored K t ht lt E F N) : Budget151.balance (T t (exp K) E) F N := by
  intro u hu c m
  obtain ⟨sites,f,sep,ext,hg,y,count⟩ := g c m
  refine bridge_group t (exp K) ht lt (exp_pos _) E m sites sep f ext hg (F c) (N c)
    ?_ count hu
  intro x
  rw [total_field (slab_ising K t ht lt hc E m)]
  exact y x

theorem two_step (K t : ℝ) (hk : 0≤K) (ht : 0<t) (lt : t<1)
    (hc : compatible (exp K) t) (E : Finset (I × I)) (hd : ∀ i, degree E i ≤ 4)
    (l : List I) (all : ∀ i, i∈l) (nd : l.Nodup)
    (W : ℝ) (hw : 1≤W) :
    ∃ z, IsRoot (T t (exp K) E) l 2 z ∧ (∀ w, IsRoot (T t (exp K) E) l 2 w → w=z) ∧
    ∀ (k : ℕ) (F N : C → Track I → ℝ),
      Colored K t ht lt E F N → count_bound W N →
      |interior 2 l k (T t (exp K) E) z W F| ≤
        (1+Fintype.card C * log (2 * (1 + exp (12*K))))/W := by
  have hq := Real.one_le_exp_iff.mpr hk
  obtain ⟨z,r,s,b⟩ := from_ising (C:=C) ht lt hq hc E hd l all nd 0 W hw
  refine ⟨z,r,s,fun k F N g size => ?_⟩
  have v := b k F N (to_bound K t ht lt hc E F N g) size
  rw [cutoff_two,←Real.exp_nat_mul] at v
  norm_num at v
  exact v
#print axioms to_bound
#print axioms two_step
end Budget151

