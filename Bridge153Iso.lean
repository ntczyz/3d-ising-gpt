import Bridge153Wave
open scoped Matrix BigOperators
open Finset Tile148 Pauli149 Mirror150 Return150 Words151
noncomputable section
namespace Bridge153
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
local notation "U" => Config I
local notation "W" => Config J

theorem isolated_wave (R : ℕ) (X : Mat J) (t : ℝ) (u : List I) (nd : u.Nodup)
    (D : Finset I) (rem : ∀ k∈u, k∉D) :
    process R (base I t X) (u.map Sum.inl) * wave J u D =
      wave J u D * iterate t R u.length (t^D.card • X) := by
  induction u using List.reverseRecOn generalizing D with
  | nil => exact start_wave X t D
  | append_singleton u i ih =>
    have f : i∉D := rem i (by simp)
    have r (k : I) (hk : k∈u) : k∉D := rem k (by simp [hk])
    have r' (k : I) (hk : k∈u) : k∉insert i D := by
      have ne : k≠i := fun e => (List.nodup_append.mp nd).2.2 hk (by simp [e])
      simp [ne,r k hk]
    have b := ih nd.of_append_left (insert i D) r'
    rw [card_insert_of_not_mem f,pow_succ',mul_smul] at b
    rw [List.map_append,Restart151.process_append,List.map_singleton,process,process,
      List.length_append,List.length_singleton,iterate]
    exact wave_return u D i f _ _ _ (ih nd.of_append_left D r) b R

theorem empty_base (X : Mat J) (t q z : ℝ) :
    glue (series (z • T (I:=I) t q ∅) X atom) = base I t (z • X) := by
  rw [series_atom]
  ext
  simp only [base,glue,T,Matrix.mul_diagonal,Matrix.diagonal_mul,
    half,boltzmann,prod_empty,Real.sqrt_one,one_mul,mul_one,Matrix.smul_apply,smul_eq_mul]
  ring

theorem isolated_process (R : ℕ) (u : List I) (all : ∀ i, i∈u)
    (X : Mat J) (t q z : ℝ) :
    process R (base I t (z • X)) (u.map Sum.inl) =
      plug I (compressed R u (T t q ∅) X z) := by
  rw [←empty_base X t q z,←glue_run valid_atom,series_restrict R u all]

theorem wave_at (u : List I) (x y : W) :
    wave J u ∅ (Sum.elim plus x) y = if x=y then 1 else 0 := by
  simp [wave,chi,Diagonal148.color,plus,Function.comp_def]

theorem wave_on (u : List I) (M : Mat J) (x y : W) :
    (wave J u ∅ * M) (Sum.elim plus x) y = M x y := by
  simp [Matrix.mul_apply,wave_at,ite_mul]

theorem plug_on (u : List I) (M : Mat J) (x y : W) :
    (plug I M * wave J u ∅) (Sum.elim plus x) y = M x y := by
  rw [Matrix.mul_apply,sum_eq_single (Sum.elim plus y : Config (I ⊕ J))]
  · rw [plug_entry,if_pos ⟨rfl,rfl⟩,wave_at,if_pos rfl,mul_one]
    rfl
  · intro a _ ne
    by_cases h : a ∘ Sum.inl=plus
    · have e : a ∘ Sum.inr ≠ y := by
        intro h'
        apply ne
        funext k
        cases k with
        | inl i => exact congrFun h i
        | inr j => exact congrFun h' j
      simp [wave,e]
    · simp [plug_entry,h]
  · simp

theorem isolated (R : ℕ) (u : List I) (all : ∀ i, i∈u) (nd : u.Nodup)
    (X : Mat J) (t q z : ℝ) :
    compressed R u (T t q ∅) X z = iterate t R u.length (z • X) := by
  have h := isolated_wave R (z • X) t u nd ∅ (by simp)
  rw [isolated_process R u all X t q z,card_empty,pow_zero,one_smul] at h
  ext x y
  rw [←plug_on u (compressed R u (T t q ∅) X z) x y,h,wave_on]

theorem isolated_readout (R : ℕ) (u : List I) (all : ∀ i, i∈u) (nd : u.Nodup)
    (w : List J) (t q z : ℝ) (hq : 0<q) (G : Finset (J × J)) :
    test R (order u w) (T t q (union ∅ G)) z =
      process R (iterate t R u.length (z • T t q G)) w plus plus := by
  rw [readout R u all _ _ _ _ hq,isolated R u all nd]

theorem isolated_two (t : ℝ) (n : ℕ) (X : Mat J) :
    iterate t 2 (n+1) X =
    avg (iterate t 2 n X) (iterate t 2 n (t • X)) +
    diff (iterate t 2 n X) (iterate t 2 n (t • X)) ^ 2 := by
  rw [iterate]
  exact pairStep_two _ _

#print axioms isolated_wave
#print axioms isolated
#print axioms isolated_readout
#print axioms isolated_two
end Bridge153
