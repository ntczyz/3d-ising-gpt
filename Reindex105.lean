import WalkSum105
namespace Reindex105
open WalkWords105 WordCount105 BigOperators
open CoreGeometry105 (level)
noncomputable section

abbrev Code (d : ℕ) := (p : ℕ) × (k : ℕ) × (Fin (d+2*p+k) → Dir)

def codes (d P J : ℕ) : Finset (Code d) :=
  (Finset.range (P+1)).sigma (fun p => (Finset.range (J+1)).sigma (fun k => classWords (d+2*p+k) k p))

def word {d : ℕ} (c : Code d) := List.ofFn c.2.2

theorem encode {d n k p : ℕ} (v : Fin n → Dir) (hk : (pack v).1.card=k) (hp : (flips v).card=p)
    (endpt : WalkWords105.finish 0 (List.ofFn v)=level d 0) :
    ∃ g∈classWords (d+2*p+k) k p,List.ofFn g=List.ofFn v := by
  rw [exact_endpoint] at endpt
  have a := congrArg Prod.fst endpt
  have b := congrArg Prod.snd endpt
  change (n:ℤ)-(pack v).1.card-2*(flips v).card=d at a
  rw [hk,hp] at a
  have len : n=d+2*p+k := by omega
  subst n
  exact ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk,hp,b⟩,rfl⟩

theorem cover (d B : ℕ) : endpointWords B 0 (level d 0) ⊆ (codes d B (max B (d+1))).image word := by
  intro w hw
  obtain ⟨hm,en⟩ := Finset.mem_filter.mp hw
  have le := (upto_spec B w).1 hm
  let v := w.get
  let k := (pack v).1.card
  let p := (flips v).card
  have pk : p≤B := (Finset.card_le_univ (flips v)).trans (by simpa using le)
  have kk : k≤B := (Finset.card_le_univ (pack v).1).trans (by simpa using le)
  have h : WalkWords105.finish 0 (List.ofFn v)=level d 0 := by simpa [v] using en
  obtain ⟨g,hg,eq⟩ := encode (k:=k) (p:=p) v rfl rfl h
  exact Finset.mem_image.mpr ⟨⟨p,k,g⟩,Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le pk),
    Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (kk.trans (le_max_left _ _))),hg⟩⟩,eq.trans (List.ofFn_get w)⟩

theorem image_le {A B : Type*} [DecidableEq A] [DecidableEq B] (S : Finset A) (f : A → B)
    (g : B → ℝ) (pos : ∀ i,0≤g i) : ∑ b∈S.image f,g b ≤ ∑ a∈S,g (f a) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.image_insert,Finset.sum_insert ha]
    by_cases h : f a∈S.image f
    · rw [Finset.insert_eq_of_mem h]; linarith [pos (f a)]
    · rw [Finset.sum_insert h]; linarith

theorem total (d P J : ℕ) (u : ℝ) :
    ∑ c∈codes d P J,u^(word c).length = u^d * ∑ p∈Finset.range (P+1),WalkSum105.row d J p u := by
  rw [codes,Finset.sum_sigma,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_sigma,WalkSum105.row,WalkSum105.monoWeight,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [word,List.length_ofFn,Finset.sum_const,nsmul_eq_mul,exact_count]
  rw [show d+2*p+k-k=d+2*p by omega]
  simp only [Nat.cast_mul,ThinPaths105.words,pow_add]
  ring

theorem upper (d B : ℕ) (u : ℝ) (hu : 0≤u) (tiny : 4*u<1)
    (small : PathSqueeze105.back (d+1) u<1) :
    ∑ w∈endpointWords B 0 (level d 0),u^w.length ≤ u^d *
    (CoreLimit105.core (d+1) u + PathSqueeze105.repeated (d+1) u +
    PathSqueeze105.whole (d+1) u * (PathSqueeze105.back (d+1) u / (1-PathSqueeze105.back (d+1) u))) := by
  have a := Finset.sum_le_sum_of_subset_of_nonneg (cover d B) (fun w _ _ => pow_nonneg hu w.length)
  have b := image_le (codes d B (max B (d+1))) word (fun w => u^w.length) (fun _ => pow_nonneg hu _)
  have c := (a.trans b)
  rw [total] at c
  exact c.trans (mul_le_mul_of_nonneg_left (WalkSum105.rectangle d _ B u hu tiny (le_max_right _ _) small) (pow_nonneg hu _))

end
end Reindex105

