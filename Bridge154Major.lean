import Bridge154Adaptive
open scoped Matrix BigOperators
open Finset Tile148 Mirror150 Return150 Words151
noncomputable section
namespace Bridge154
variable {U : Type*} [Fintype U] [DecidableEq U]
variable {A : Lang U} {s : U → Bool} {d : ℕ}
variable {K : Step U} {v : Future U}

theorem cost_nn (pos : 0≤K) (i j : U) (q a : List U) :
    0 ≤ cost K j q i a := by
  induction a generalizing i with
  | nil => exact pos i j q
  | cons x a ih => exact mul_nonneg (pos _ _ _) (ih x)

theorem part_mono {u : Future U} (h : u ≤ v) (p : U → Bool) : part p u ≤ part p v := by
  intro i q
  cases e : p i
  · simp [part,e]
  simpa only [part,e,ite_true] using h i q

theorem back_mono {u : Future U} {B : Lang U} (pos : 0≤K) (ha : A ≤ B)
    (hv : 0≤v) (hu : u≤v) : back K A u ≤ back K B v := by
  intro j q
  apply sum_le_sum
  intro i _
  refine le_trans (sum_le_sum (s:=A i j) fun a _ =>
    mul_le_mul_of_nonneg_left (hu i (a++j::q)) (cost_nn pos i j q a)) ?_
  exact sum_le_sum_of_subset_of_nonneg (ha i j)
    (fun a _ _ => mul_nonneg (cost_nn pos i j q a) (hv i _))

theorem seek_incr (A : Lang U) (p : U → Bool) (n : ℕ) :
    seek A p n ≤ seek A p (n+1) := by
  induction n with
  | zero => intro i j a ha; simp [seek] at ha
  | succ n ih =>
    intro i j a ha
    rw [seek,mem_union] at ha
    rw [seek,mem_union]
    rcases ha with h|h
    · exact Or.inl h
    right
    obtain ⟨x,hx,e⟩ := mem_biUnion.mp h
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_via.mp e
    exact mem_biUnion.mpr ⟨x,hx,mem_via.mpr ⟨a,ha,b,ih x j hb,rfl⟩⟩

theorem back_split (K : Step U) (A : Lang U) (p : U → Bool) (v : Future U) :
    back K A v = back K A (part p v) + back K A (part (off p) v) := by
  funext j q
  simp only [back,Pi.add_apply,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases h : p i <;> simp [chargePath,part,off,h]

theorem narrow_major (ok : valid A s d) (pos : 0≤K) (hv : 0≤v) (major : back K A v ≤ v)
    (p : U → Bool) (n : ℕ) : back K (narrow A p n) v ≤ part p v := by
  rw [narrow_back]
  have hp (r : U → Bool) : 0≤part r v := by
    intro i q
    cases h : r i
    · simp [part,h]
    simpa only [part,h,ite_true] using hv i q
  cases n with
  | zero =>
    intro j q
    simpa [back,seek] using hp p j q
  | succ n =>
    apply le_of_add_le_add_right (a:=back K (seek A p (n+1)) (part (off p) v))
    rw [←back_split,seek_back ok]
    exact add_le_add (part_mono major p)
      (back_mono pos (seek_incr A p n) (hp _) (part_mono major _))

variable {I : Type*} [Fintype I] [DecidableEq I]
theorem run_major {A : Lang (Config I)} {s : Config I → Bool}
    {K : Step (Config I)} {v : Future (Config I)}
    (ok : valid A s d) (pos : 0≤K) (hv : 0≤v) (major : back K A v ≤ v)
    (R : ℕ) (w : List I) : back K (run R A w) v ≤ v := by
  induction w generalizing A s d with
  | nil => exact major
  | cons i w ih =>
    have e := narrow_major ok pos hv major (pin i) R
    apply ih (valid_narrow ok _ _)
    refine e.trans ?_
    intro j q
    cases h : pin i j <;> simp [part,h]
    exact hv j q

theorem run_append (R : ℕ) (A : Lang (Config I)) (u w : List I) :
    run R A (u++w) = run R (run R A u) w := by
  induction u generalizing A with
  | nil => rfl
  | cons _ _ ih => exact ih _

#print axioms back_mono
#print axioms narrow_major
#print axioms run_major
end Bridge154
