import Bridge151Path
open scoped BigOperators Matrix
open Words151 Pauli149 Tile148 Finset Real
noncomputable section
namespace Bridge151
variable {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}

abbrev Links (m : ℕ) (E : Finset (I × I)) := Fin (m+1) × (I ⊕ E)

def slabGraph (t q : ℝ) (ht : 0<t) (lt : t<1) (hq : 0<q)
    (E : Finset (I × I)) (m : ℕ) : Graph (Slab m I) (Links m E) where
  src e := match e.2 with
    | .inl i => departure m e.1 i
    | .inr p => arrival m e.1 p.val.1
  dst e := match e.2 with
    | .inl i => arrival m e.1 i
    | .inr p => arrival m e.1 p.val.2
  bond e a b := match e.2 with
    | .inl _ => edge t a b
    | .inr _ => if a=b then q else q⁻¹
  pos e a b := by
    rcases e with ⟨j,_|p⟩
    · exact div_pos (pair_range t ht lt a b) (by norm_num)
    · dsimp; split <;> positivity

theorem slab_weight (t q : ℝ) (ht : 0<t) (lt : t<1) (hq : 0<q)
    (E : Finset (I × I)) (x : Config (Slab m I)) :
    W (slabGraph t q ht lt hq E m) x = productPath (T t q E) plus (word x) := by
  rw [path_transfer t q hq,W,Fintype.prod_prod_type]
  apply prod_congr rfl
  intro j _
  rw [Fintype.prod_sum_type]
  have h : (∏ e : E, if arrive x j e.val.1=arrive x j e.val.2 then q else q⁻¹) =
      boltzmann q E (arrive x j) := prod_coe_sort E
        (fun e => if arrive x j e.1=arrive x j e.2 then q else q⁻¹)
  rw [←h]
  rfl

theorem bridge_group (t q : ℝ) (ht : 0<t) (lt : t<1) (hq : 0<q)
    (E : Finset (I × I)) (m : ℕ) (C : Finset (Slab m I))
    (ok : separate (slabGraph t q ht lt hq E m) C)
    (g : Config (Slab m I) → C → ℝ) (ext : External C g) (hg : ∀ x i, |g x i|≤1)
    (Y : List (Config I) → ℝ) (count : List (Config I) → ℝ)
    (hy : ∀ x : Config (Slab m I),
      Y (word x) = Total (slabGraph t q ht lt hq E m) C g x)
    (hn : ∀ x : Config (Slab m I), count (word x) = C.card)
    {u : ℝ} (hu : |u|≤1) :
    (∑ w ∈ bridges plus m,
       productPath (T t q E) plus w * exp (u*Y w - u^2 * count w)) ≤
    ∑ w ∈ bridges plus m, productPath (T t q E) plus w := by
  rw [←reindex,←reindex]
  simp only [hy,hn,←slab_weight t q ht lt hq]
  exact weighted ok ext hg hu

#print axioms slab_weight
#print axioms bridge_group
end Bridge151
