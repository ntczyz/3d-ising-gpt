import SourceTrail105

namespace Isolated105
open GraphSources105 (ends deg source)
open SourceTrail105 (Valid Vacuum)
open Finset BigOperators
noncomputable section
variable {V I : Type*} [DecidableEq V] [DecidableEq I]

inductive Reach (a b : I → V) (H : Finset I) (x : V) : V → Prop
  | root : Reach a b H x x
  | forward (e : I) : e∈H → Reach a b H x (a e) → Reach a b H x (b e)
  | backward (e : I) : e∈H → Reach a b H x (b e) → Reach a b H x (a e)

def away (a b : I → V) (E P : Finset I) (x : V) : Finset I := by
  classical
  exact E.filter (fun e => ¬Reach a b P x (a e) ∧ ¬Reach a b P x (b e))

theorem mono (a b : I → V) {P H : Finset I} (sub : P⊆H) {x y : V}
    (h : Reach a b P x y) : Reach a b H x y := by
  induction h with
  | root => exact .root
  | forward e he _ ih => exact .forward e (sub he) ih
  | backward e he _ ih => exact .backward e (sub he) ih

theorem component (a b : I → V) (E P R : Finset I) (x y : V)
    (sub : R⊆away a b E P x) : Reach a b (P∪R) x y ↔ Reach a b P x y := by
  classical
  constructor
  · intro h
    induction h with
    | root => exact .root
    | forward e he _ ih =>
      rcases Finset.mem_union.mp he with hp|hr
      · exact .forward e hp ih
      · exact ((Finset.mem_filter.mp (sub hr)).2.1 ih).elim
    | backward e he _ ih =>
      rcases Finset.mem_union.mp he with hp|hr
      · exact .backward e hp ih
      · exact ((Finset.mem_filter.mp (sub hr)).2.2 ih).elim
  · exact mono a b (Finset.subset_union_left P R)

def Rooted (a b : I → V) (P : Finset I) (x : V) := ∀ e∈P, Reach a b P x (a e)

def picked (a b : I → V) (H : Finset I) (x : V) : Finset I := by
  classical
  exact H.filter (fun e => Reach a b H x (a e))

theorem recover (a b : I → V) (E P R : Finset I) (x : V) (path : Rooted a b P x)
    (sub : R⊆away a b E P x) :
    picked a b (P∪R) x=P := by
  classical
  ext e
  simp only [picked,Finset.mem_filter,Finset.mem_union]
  constructor
  · rintro ⟨hp|hr,h⟩
    · exact hp
    · exact ((Finset.mem_filter.mp (sub hr)).2.1 ((component _ _ _ _ _ _ _ sub).1 h)).elim
  · intro hp
    exact ⟨Or.inl hp,(component _ _ _ _ _ _ _ sub).2 (path e hp)⟩

theorem disjoint (a b : I → V) (E P R : Finset I) (x : V) (path : Rooted a b P x)
    (sub : R⊆away a b E P x) : Disjoint P R := by
  classical
  exact Finset.disjoint_left.mpr (fun {e} hp hr => (Finset.mem_filter.mp (sub hr)).2.1 (path _ hp))

theorem valid_union (a b : I → V) (P R : Finset I) (x y : V)
    (h : Valid a b P x y) (v : Vacuum a b R) (dis : Disjoint P R) : Valid a b (P∪R) x y := by
  intro z
  have e := (h z).add (v z)
  simpa only [deg,Finset.sum_union dis,add_assoc] using e

theorem lower [Fintype V] (a b : I → V) (E : Finset I) (x y : V) (u : ℝ) (hu : 0≤u)
    (F : Finset (Finset I)) (sub : ∀ p∈F,p⊆E) (path : ∀ p∈F,Rooted a b p x)
    (src : ∀ p∈F, Valid a b p x y) :
    ∑ p∈F,u^p.card * source (away a b E p x) a b u (fun _ => 0) ≤ source E a b u (ends x y) := by
  classical
  let D (p : Finset I) := (away a b E p x).powerset.filter (Vacuum a b)
  let S := E.powerset.filter (fun H => Valid a b H x y)
  let domain := F.sigma D
  let key (t : (_ : Finset I) × Finset I) := t.1∪t.2
  have decode (t) (ht : t∈domain) : t.1∈F ∧ t.2⊆away a b E t.1 x ∧ Vacuum a b t.2 := by
    have pair := Finset.mem_sigma.mp ht
    have rr := Finset.mem_filter.mp pair.2
    exact ⟨pair.1,Finset.mem_powerset.mp rr.1,rr.2⟩
  have inj : Set.InjOn key (↑domain) := by
    intro t ht v hv eq
    obtain ⟨pt,rt,_⟩ := decode t ht
    obtain ⟨pv,rv,_⟩ := decode v hv
    have e : t.1=v.1 := (recover _ _ _ _ _ _ (path _ pt) rt).symm.trans <|
      (congrArg (fun H => picked a b H x) eq).trans (recover _ _ _ _ _ _ (path _ pv) rv)
    rcases t with ⟨p,r⟩
    rcases v with ⟨q,s⟩
    change p=q at e
    subst q
    suffices r=s by rw [this]
    have dr := Finset.disjoint_left.mp (disjoint _ _ _ _ _ _ (path _ pt) rt)
    have ds := Finset.disjoint_left.mp (disjoint _ _ _ _ _ _ (path _ pv) rv)
    change p∪r=p∪s at eq
    ext i
    have hi : (i∈p ∨ i∈r) ↔ (i∈p ∨ i∈s) := by simp only [←Finset.mem_union,eq]
    by_cases hp : i∈p
    · exact iff_of_false (dr hp) (ds hp)
    · simpa [hp] using hi
  have inclusion : domain.image key ⊆ S := by
    intro H h
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨pt,rt,vac⟩ := decode t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset (sub _ pt)
      (Finset.Subset.trans rt (Finset.filter_subset _ _))),
      valid_union _ _ _ _ _ _ (src _ pt) vac (disjoint _ _ _ _ _ _ (path _ pt) rt)⟩
  have bound := Finset.sum_le_sum_of_subset_of_nonneg inclusion (fun H _ _ => pow_nonneg hu H.card)
  rw [Finset.sum_image (fun a ha b hb e => inj ha hb e)] at bound
  have evalD (p) : source (away a b E p x) a b u (fun _ => 0)=∑ r∈D p,u^r.card := by
    simp [D,Vacuum,source,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r _
    split_ifs <;> rfl
  have evalS : source E a b u (ends x y)=∑ H∈S,u^H.card := by
    simp [S,Valid,source,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r _
    split_ifs <;> rfl
  rw [evalS]
  apply le_trans (le_of_eq _) bound
  dsimp only [domain]
  rw [Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro p hp
  rw [evalD,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have rt := Finset.mem_powerset.mp (Finset.mem_filter.mp hr).1
  simp [key,Finset.card_union_of_disjoint (disjoint _ _ _ _ _ _ (path _ hp) rt),pow_add]

theorem gibbs_lower [Fintype V] (a b : I → V) (E : Finset I) (x y : V) (K c : ℝ)
    (hu : 0≤Real.tanh K) (F : Finset (Finset I)) (sub : ∀ p∈F,p⊆E)
    (path : ∀ p∈F,Rooted a b p x) (src : ∀ p∈F, Valid a b p x y)
    (avoid : ∀ p∈F,c*source E a b (Real.tanh K) (fun _ => 0) ≤
      source (away a b E p x) a b (Real.tanh K) (fun _ => 0)) :
    c*(∑ p∈F,(Real.tanh K)^p.card) ≤
      GraphSources105.gibbs E a b K (ends x y)/GraphSources105.gibbs E a b K (fun _ => 0) := by
  rw [GraphSources105.exact_correlation]
  apply (le_div_iff (lt_of_lt_of_le zero_lt_one (GraphSources105.vacuum_ge_one E a b _ hu))).2
  apply le_trans _ (lower a b E x y _ hu F sub path src)
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p hp
  simpa only [mul_assoc,mul_left_comm] using
    mul_le_mul_of_nonneg_left (avoid p hp) (pow_nonneg hu p.card)

end
end Isolated105

