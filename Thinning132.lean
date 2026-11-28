import CoverEvents132
namespace Thinning132
open GraphSources105 CoveredSources132 CoverEvents132
open scoped BigOperators
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]

def footprint (a b : I → V) (B : Finset I) := B.image a ∪ B.image b

def takeBond (w : ℝ) (a b : I → V) (s : V → Bool) (e : I) :=
  (1-w^2)*(active (s (a e))*active (s (b e)))
def skipBond (w : ℝ) (a b : I → V) (s : V → Bool) (e : I) :=
  base w (s (a e))*base w (s (b e))

def density (w : ℝ) (a b : I → V) (s : V → Bool) (E A : Finset I) :=
  (∏ e∈A,takeBond w a b s e)*∏ e∈E\A,skipBond w a b s e

def row (w : ℝ) (a b : I → V) (s : V → Bool) (E : Finset I) :=
  ∏ e∈E,(takeBond w a b s e+skipBond w a b s e)

theorem factor (w : ℝ) (a b : I → V) (s : V → Bool) (E A : Finset I) :
    density w a b s E A=(1-w^2)^A.card*
      ∏ v,(active (s v)^deg a b A v*base w (s v)^deg a b (E\A) v) := by
  unfold density takeBond skipBond
  rw [Finset.prod_mul_distrib,Finset.prod_const,incidence (fun v => active (s v)),
    incidence (fun v => base w (s v)),Finset.prod_mul_distrib,mul_assoc]

theorem column (w : ℝ) (a b : I → V) (E A : Finset I) (f : V → Bool → ℝ) :
    (∑ s : V → Bool,(∏ v,f v (s v))*density w a b s E A)=(1-w^2)^A.card*
      ∏ v,(f v false*w^deg a b (E\A) v+if deg a b A v=0 then f v true else 0) := by
  simp_rw [factor,←mul_assoc, mul_comm (∏ v,f v _) ((1-w^2)^A.card),mul_assoc,
    ←Finset.prod_mul_distrib]
  rw [←Finset.mul_sum]
  congr 1
  have sep := Finset.prod_univ_sum (fun _ : V => (Finset.univ : Finset Bool))
    (fun v s => f v s*(active s^deg a b A v*base w s^deg a b (E\A) v))
  rw [Fintype.piFinset_univ] at sep
  rw [←sep]
  apply Finset.prod_congr rfl
  intro v _
  rw [Fintype.sum_bool]
  cases deg a b A v <;> simp [base,active,add_comm]

theorem mass (w : ℝ) (a b : I → V) (E A : Finset I) :
    (∑ s : V → Bool,density w a b s E A)=term a b w (fun _ => 0) E A := by
  simpa [site,term] using column w a b E A (fun _ _ => 1)

theorem row_sum (w : ℝ) (a b : I → V) (s : V → Bool) (E : Finset I) :
    (∑ A∈E.powerset,density w a b s E A)=row w a b s E :=
  (Finset.prod_add _ _ _).symm

theorem row_flip (w : ℝ) (a b : I → V) (s : V → Bool) (E : Finset I) :
    row w a b (flip s) E=row w a b s E := by
  apply Finset.prod_congr rfl
  intro e _
  cases h : s (a e) <;> cases k : s (b e) <;>
    simp [takeBond,skipBond,CoverEvents132.flip,h,k,base,active] <;> ring

theorem forcing {E B : Finset I} (sub : B⊆E) (t c : I → ℝ) :
    (∑ A∈E.powerset,if B⊆A then (∏ e∈A,t e)*∏ e∈E\A,c e else 0)=
      (∏ e∈B,t e)*∏ e∈E\B,(t e+c e) := by
  classical
  let rem := fun e => if e∈B then 0 else c e
  have each (A : Finset I) (_ : A∈E.powerset) :
      (if B⊆A then (∏ e∈A,t e)*∏ e∈E\A,c e else 0)=
        (∏ e∈A,t e)*∏ e∈E\A,rem e := by
    by_cases h : B⊆A
    · rw [if_pos h]
      congr 1
      apply Finset.prod_congr rfl
      intro e he
      exact (if_neg (fun (hb : e∈B) => (Finset.mem_sdiff.mp he).2 (h hb))).symm
    · obtain ⟨e,he,ha⟩ := Finset.not_subset.mp h
      rw [if_neg h,Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨sub he,ha⟩) (show rem e=0 by simp [rem,he]),mul_zero]
  rw [Finset.sum_congr rfl each,←Finset.prod_add]
  let p := fun e => t e+rem e
  change (∏ e∈E,p e)=_
  rw [←Finset.prod_sdiff sub (f:=p)]
  have l : (∏ e∈B,p e)=∏ e∈B,t e := by
    apply Finset.prod_congr rfl
    intro e he; simp [p,rem,he]
  have r : (∏ e∈E\B,p e)=∏ e∈E\B,(t e+c e) := by
    apply Finset.prod_congr rfl
    intro e he; simp [p,rem,(Finset.mem_sdiff.mp he).2]
  rw [l,r,mul_comm]

def pins (J : Finset V) (sign : Bool) (s : V → Bool) : Prop := ∀ v∈J,s v=sign
instance (J : Finset V) (sign : Bool) (s : V → Bool) : Decidable (pins J sign s) :=
  inferInstanceAs (Decidable (∀ v∈J,s v=sign))

theorem forced_row (w : ℝ) (a b : I → V) (s : V → Bool) {E B : Finset I} (sub : B⊆E) :
    (∑ A∈E.powerset,if B⊆A then density w a b s E A else 0)=
      (1-w^2)^B.card*(if pins (footprint a b B) false s then row w a b s E else 0) := by
  classical
  unfold density
  rw [forcing sub]
  let g := fun e => takeBond w a b s e+skipBond w a b s e
  have pin : pins (footprint a b B) false s ↔ ∀ e∈B,s (a e)=false ∧ s (b e)=false := by
    simp only [pins,footprint,Finset.mem_union,Finset.mem_image]
    constructor
    · intro h e he; exact ⟨h _ (Or.inl ⟨_,he,rfl⟩),h _ (Or.inr ⟨_,he,rfl⟩)⟩
    · rintro h v (⟨e,he,rfl⟩|⟨e,he,rfl⟩)
      · exact (h e he).1
      · exact (h e he).2
  by_cases h : pins (footprint a b B) false s
  · rw [if_pos h]
    have o : (∏ e∈B,takeBond w a b s e)=(1-w^2)^B.card := by
      rw [←Finset.prod_const]
      apply Finset.prod_congr rfl
      intro e he; simp [takeBond,(pin.mp h e he).1,(pin.mp h e he).2,active]
    have eq : ∏ e∈B,g e=1 := Finset.prod_eq_one (fun e he => by
      simp [g,takeBond,skipBond,(pin.mp h e he).1,(pin.mp h e he).2,active,base];ring)
    rw [o]; congr 1
    change (∏ e∈E\B,g e)=∏ e∈E,g e
    rw [←Finset.prod_sdiff sub (f:=g),eq,mul_one]
  · rw [if_neg h,mul_zero]
    have bad := mt pin.mpr h
    push_neg at bad
    obtain ⟨e,he,hs⟩ := bad
    have van : takeBond w a b s e=0 := by
      cases l : s (a e) <;> cases r : s (b e) <;> simp_all [takeBond,active]
    rw [Finset.prod_eq_zero he van,zero_mul]

#print axioms forced_row
end
end Thinning132
