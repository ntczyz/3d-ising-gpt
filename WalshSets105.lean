import ResumStar105
namespace WalshSets105
open BigOperators Finset ResumStar105
noncomputable section
variable {I : Type*} [DecidableEq I]
def E (S : Finset I) (f : I → ℝ) (k : ℕ) := ∑ H∈S.powersetCard k,H.prod f
theorem listE (S : Finset I) (f : I → ℝ) : ∀ k,e (S.toList.map f) k=E S f k := by
  induction S using Finset.induction_on with
  | empty => intro k; cases k <;> simp [E,e,Finset.powersetCard_eq_empty.mpr (by simp : (∅ : Finset I).card < _+1)]
  | @insert i S no ih =>
    intro k
    rw [permE ((Finset.toList_insert no).map f),List.map_cons]
    cases k with
    | zero => simp [E,e]
    | succ k =>
      have nh (H : Finset I) (hh : H∈S.powersetCard k) : i∉H := fun v => no ((mem_powersetCard.mp hh).1 v)
      have dis : Disjoint (S.powersetCard (k+1)) ((S.powersetCard k).image (insert i)) := by
        rw [Finset.disjoint_left]
        intro H h1 h2
        obtain ⟨T,_,rfl⟩ := mem_image.mp h2
        exact no ((mem_powersetCard.mp h1).1 (mem_insert_self ..))
      have inj : Set.InjOn (insert i) (S.powersetCard k : Set (Finset I)) := by
        intro A hA B hB he
        have hh := congrArg (fun q : Finset I => q.erase i) he
        simpa [Finset.erase_insert (nh A hA),Finset.erase_insert (nh B hB)] using hh
      rw [e,ih,ih]
      unfold E
      rw [Finset.powersetCard_succ_insert no,Finset.sum_union dis,Finset.sum_image inj]
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro T ht
      rw [Finset.prod_insert (nh _ ht)]
theorem flipE {S : Finset I} {g f : I → ℝ} (eqn : ∀ i∈S,g i = -f i) (k : ℕ) :
    E S g k=(-1:ℝ)^k*E S f k := by
  unfold E; rw [Finset.mul_sum]; apply Finset.sum_congr rfl
  intro H hH
  have sub := (mem_powersetCard.mp hH).1
  rw [Finset.prod_congr rfl (fun i hi => eqn i (sub hi))]
  simp only [←neg_one_mul (f _),Finset.prod_mul_distrib,Finset.prod_const,(mem_powersetCard.mp hH).2]
def N (u : ℝ) (S : Finset I) (f : I → ℝ) := a1 u*E S f 1+a3 u*E S f 3+a5 u*E S f 5
theorem negN (u : ℝ) {S : Finset I} {g f : I → ℝ} (eqn : ∀ i∈S,g i = -f i) : N u S g= -N u S f := by
  unfold N; rw [flipE eqn 1,flipE eqn 3,flipE eqn 5]; ring
theorem localId (u : ℝ) (S : Finset I) (f : I → ℝ) (six : S.card=6) (sgn : ∀ i∈S,f i=1 ∨ f i= -1) :
    let P := ∏ i∈S,(1+u*f i)
    let M := ∏ i∈S,(1+(-u)*f i)
    (P+M)*N u S f=den u*(P-M) := by
  have h := actual u (S.toList.map f) (by simpa using six) (by
    intro v hv; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv; exact sgn _ (Finset.mem_toList.mp hi))
  simpa only [W,List.map_map,Function.comp_apply,Finset.prod_to_list,num,listE,N] using h
end
end WalshSets105
#print axioms WalshSets105.localId
