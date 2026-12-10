import LebowitzPath136

namespace LebowitzPairs136
open Finset BigOperators GraphSources105
open scoped symmDiff
noncomputable section
variable {V I : Type*} [DecidableEq V] [DecidableEq I]

theorem degree_split (a b : I → V) (F G : Finset I) (v : V) :
    deg a b (F ∆ G) v + 2*deg a b (F ∩ G) v = deg a b F v + deg a b G v := by
  let f := fun e => ends (a e) (b e) v
  have h : F ∩ G ⊆ F ∪ G := fun e he => mem_union_left _ (mem_inter.mp he).1
  have k := Finset.sum_sdiff (f:=f) h
  have l := Finset.sum_union_inter (s₁:=F) (s₂:=G) (f:=f)
  change ((F ∪ G) \ (F ∩ G)).sum f + (F ∩ G).sum f = (F ∪ G).sum f at k
  change (F ∪ G).sum f + (F ∩ G).sum f = F.sum f + G.sum f at l
  change (F ∆ G).sum f + 2*(F ∩ G).sum f = F.sum f + G.sum f
  rw [symmDiff_eq_sup_sdiff_inf]
  change ((F ∪ G) \ (F ∩ G)).sum f + 2*(F ∩ G).sum f = _
  omega

def choicePath (a b : I → V) (x y z w : V) (T : Finset I) : Finset I := by
  classical
  let Q := fun (P : Finset I) => P ⊆ T ∧ ∃ j, (j=y ∨ j=z ∨ j=w) ∧
    ∀ v, Even (ends x j v + deg a b P v)
  exact if H : ∃ P, Q P then Classical.choose H else ∅

theorem chosen (a b : I → V) (x y z w : V) (T : Finset I)
    (ht : ∀ v, Even (ends x y v + ends z w v + deg a b T v)) :
    let P := choicePath a b x y z w T
    P ⊆ T ∧ ∃ j, (j=y ∨ j=z ∨ j=w) ∧ ∀ v, Even (ends x j v + deg a b P v) := by
  classical
  obtain ⟨j,hj,P,sub,hP⟩ := LebowitzPath136.partner a b T x y z w ht
  have H : ∃ Q : Finset I, Q ⊆ T ∧ ∃ j, (j=y ∨ j=z ∨ j=w) ∧
      ∀ v, Even (ends x j v + deg a b Q v) := ⟨P,sub,j,hj,hP⟩
  simpa only [choicePath,dif_pos H] using Classical.choose_spec H

abbrev Duo (I : Type*) := Finset I × Finset I

def switch (p : Finset I → Finset I) (q : Duo I) : Duo I :=
  let P := p (q.1 ∆ q.2)
  (q.1 ∆ P,q.2 ∆ P)

theorem disagreement (F G P : Finset I) : (F ∆ P) ∆ (G ∆ P) = F ∆ G := by
  rw [symmDiff_right_comm F P (G ∆ P),symmDiff_assoc F (G ∆ P) P,
    symmDiff_symmDiff_cancel_right]

theorem involution (p : Finset I → Finset I) : Function.Involutive (switch p) := by
  rintro ⟨F,G⟩
  simp only [switch,disagreement,symmDiff_symmDiff_cancel_right]

theorem card_preserved (F G P : Finset I) (h : P ⊆ F ∆ G) :
    (F ∆ P).card + (G ∆ P).card = F.card + G.card := by
  have un : (F ∆ P) ∪ (G ∆ P) = F ∪ G := by
    ext e
    have he := @h e
    simp only [mem_union,mem_symmDiff] at *
    tauto
  have it : (F ∆ P) ∩ (G ∆ P) = F ∩ G := by
    ext e
    have he := @h e
    simp only [mem_inter,mem_symmDiff] at *
    tauto
  rw [←card_union_add_card_inter,un,it,card_union_add_card_inter]

def good (a b : I → V) (s : V → ℕ) (F : Finset I) := ∀ v, Even (s v + deg a b F v)

theorem transfer (a b : I → V) (F G P : Finset I) (s t : V → ℕ)
    (f : good a b (fun v => s v + t v) F) (g : good a b (fun _ => 0) G)
    (p : good a b s P) : good a b t (F ∆ P) ∧ good a b s (G ∆ P) := by
  constructor <;> intro v
  · have h := degree_split a b F P v
    have hf := f v
    have hp := p v
    dsimp only at hf hp
    simp only [Nat.even_iff] at *
    omega
  · have h := degree_split a b G P v
    have hg := g v
    have hp := p v
    simp only [Nat.zero_add,Nat.even_iff] at *
    omega

theorem all_disagreement (a b : I → V) (F G : Finset I) (s : V → ℕ)
    (f : good a b s F) (g : good a b (fun _ => 0) G) : good a b s (F ∆ G) := by
  intro v
  have h := degree_split a b F G v
  have hf := f v
  have hg := g v
  simp only [Nat.zero_add,Nat.even_iff] at *
  omega

theorem reorder (x y z w v : V) :
    ends x y v + ends z w v = ends x z v + ends y w v ∧
    ends x y v + ends z w v = ends x w v + ends y z v := by
  unfold ends
  omega

def family [Fintype V] (E : Finset I) (a b : I → V) (s : V → ℕ) : Finset (Finset I) := by
  classical
  exact E.powerset.filter (good a b s)

theorem mem_family [Fintype V] (E : Finset I) (a b : I → V) (s : V → ℕ) (F : Finset I) :
    F ∈ family E a b s ↔ F ⊆ E ∧ good a b s F := by
  classical
  simp [family]

theorem sum_family [Fintype V] (E : Finset I) (a b : I → V) (s : V → ℕ) (u : ℝ) :
    (family E a b s).sum (fun F => u^F.card) = source E a b u s := by
  classical
  simp only [family,Finset.sum_filter,source,good]
  apply sum_congr rfl
  intro F _
  split_ifs <;> rfl

def sector [Fintype V] (E : Finset I) (a b : I → V) (s t : V → ℕ) :=
  (family E a b s).product (family E a b t)

def weight (u : ℝ) (q : Duo I) := u^(q.1.card+q.2.card)

theorem sum_sector [Fintype V] (E : Finset I) (a b : I → V) (s t : V → ℕ) (u : ℝ) :
    (sector E a b s t).sum (weight u) = source E a b u s * source E a b u t := by
  rw [←sum_family,←sum_family]
  unfold sector
  refine (Finset.sum_product_right (s:=family E a b s) (t:=family E a b t) (f:=weight u)).trans ?_
  simp only [weight,Finset.mul_sum,Finset.sum_mul,pow_add]

theorem triangle [Fintype V] (E : Finset I) (a b : I → V) (x y z w : V) (u : ℝ) (hu : 0≤u) :
    let S := source E a b u
    S (fun v => ends x y v + ends z w v) * S (fun _ => 0) ≤
      S (ends z w) * S (ends x y) + S (ends y w) * S (ends x z) + S (ends y z) * S (ends x w) := by
  classical
  dsimp only
  let four := fun v => ends x y v + ends z w v
  let D := sector E a b four (fun _ => 0)
  let A := sector E a b (ends z w) (ends x y)
  let B := sector E a b (ends y w) (ends x z)
  let C := sector E a b (ends y z) (ends x w)
  let p := choicePath a b x y z w
  have action (q : Duo I) (hq : q∈D) :
      switch p q ∈ A ∪ B ∪ C ∧ weight u (switch p q) = weight u q := by
    rcases q with ⟨F,G⟩
    obtain ⟨hf,hg⟩ := Finset.mem_product.mp hq
    obtain ⟨fsub,fg⟩ := (mem_family E a b four F).mp hf
    obtain ⟨gsub,gg⟩ := (mem_family E a b (fun _ => 0) G).mp hg
    have ht := all_disagreement a b F G four fg gg
    obtain ⟨psub,j,hj,pj⟩ := chosen a b x y z w (F ∆ G) ht
    let P := p (F ∆ G)
    change P ⊆ F ∆ G at psub
    change good a b (ends x j) P at pj
    have subP : P ⊆ E := by
      intro e he
      rcases mem_symmDiff.mp (psub he) with h|h
      · exact fsub h.1
      · exact gsub h.1
    have incl (X : Finset I) (sub : X ⊆ E) : X ∆ P ⊆ E := by
      intro e he
      rcases mem_symmDiff.mp he with h|h
      · exact sub h.1
      · exact subP h.1
    have memS (s t : V → ℕ) (same : four = fun v => s v + t v) (hp : good a b s P) :
        switch p (F,G) ∈ sector E a b t s := by
      rw [same] at fg
      obtain ⟨l,r⟩ := transfer a b F G P s t fg gg hp
      exact mem_product.mpr ⟨(mem_family ..).mpr ⟨incl F fsub,l⟩,(mem_family ..).mpr ⟨incl G gsub,r⟩⟩
    constructor
    · rcases hj with hj|hj|hj <;> subst j
      · exact mem_union_left _ (mem_union_left _ (memS _ _ rfl pj))
      · exact mem_union_left _ (mem_union_right _ (memS _ _ (funext fun v => (reorder x y z w v).1) pj))
      · exact mem_union_right _ (memS _ _ (funext fun v => (reorder x y z w v).2) pj)
    · exact congrArg (fun n : ℕ => u^n) (card_preserved F G P psub)
  have pos (q : Duo I) : 0≤weight u q := pow_nonneg hu _
  have bound (S T : Finset (Duo I)) :
      (S ∪ T).sum (weight u) ≤ S.sum (weight u) + T.sum (weight u) := by
    have h := Finset.sum_union_inter (s₁:=S) (s₂:=T) (f:=weight u)
    have g : 0 ≤ (S ∩ T).sum (weight u) := sum_nonneg (fun q _ => pos q)
    linarith
  have hsum : D.sum (weight u) ≤ A.sum (weight u)+B.sum (weight u)+C.sum (weight u) := calc
    _ = D.sum (fun q => weight u (switch p q)) := sum_congr rfl (fun q h => (action q h).2.symm)
    _ = (D.image (switch p)).sum (weight u) := (sum_image (fun _ _ _ _ h => (involution p).injective h)).symm
    _ ≤ (A ∪ B ∪ C).sum (weight u) := sum_le_sum_of_subset_of_nonneg
      (fun q h => by obtain ⟨r,hr,rfl⟩ := mem_image.mp h; exact (action r hr).1)
      (fun q _ _ => pos q)
    _ ≤ _ := (bound (A ∪ B) C).trans (add_le_add_right (bound A B) _)
  simpa only [D,A,B,C,sum_sector,four] using hsum

/-- Zero-field ferromagnetic finite-volume Gibbs four-point inequality.
The four labels may coincide. The finite edge set may have parallel bonds or loops. -/
theorem gibbs_four [Fintype V] (E : Finset I) (a b : I → V) (x y z w : V) (K : ℝ) (hK : 0≤K) :
    let corr := fun s => gibbs E a b K s / gibbs E a b K (fun _ => 0)
    corr (fun v => ends x y v + ends z w v) ≤
      corr (ends z w)*corr (ends x y) + corr (ends y w)*corr (ends x z) +
      corr (ends y z)*corr (ends x w) := by
  dsimp only
  simp only [exact_correlation]
  let u := Real.tanh K
  let S := source E a b u
  let D := S (fun _ => 0)
  have hu : 0 ≤ u := by
    dsimp [u]
    rw [Real.tanh_eq_sinh_div_cosh,Real.sinh_eq]
    exact div_nonneg (div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by norm_num)) (Real.cosh_pos _).le
  have pos : 0 < D := lt_of_lt_of_le (by norm_num) (vacuum_ge_one E a b u hu)
  have h := triangle E a b x y z w u hu
  change S _ / D ≤ S _ / D * (S _ / D) + S _ / D * (S _ / D) + S _ / D * (S _ / D)
  rw [div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,←add_div,←add_div]
  apply (le_div_iff (mul_pos pos pos)).2
  rw [←mul_assoc,div_mul_cancel₀ _ pos.ne']
  exact h

#print axioms gibbs_four
#print axioms degree_split
#print axioms chosen
#print axioms involution
#print axioms card_preserved
#print axioms transfer
#print axioms triangle
end
end LebowitzPairs136

