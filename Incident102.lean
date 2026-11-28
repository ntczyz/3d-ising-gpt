import WordMass102
import Sparse57

namespace Incident102
open Sparse57 (Point)

abbrev Edge := Point × Fin 3
def tip (e : Edge) : Point :=
  let (x,y,z) := e.1
  if e.2=0 then (x+1,y,z) else if e.2=1 then (x,y+1,z) else (x,y,z+1)
def inside (r : ℕ) (p : Point) : Prop :=
  1≤p.1 ∧ p.1≤(r:ℤ) ∧ p.2.1=0 ∧ p.2.2=0
def incident (r : ℕ) (e : Edge) : Prop := inside r e.1 ∨ inside r (tip e)

/-- r+1 horizontal bonds followed by four transverse bonds per site. -/
def slot (r : ℕ) (e : Edge) : ℤ :=
  if e.2=0 then e.1.1 else
    4*e.1.1+(r:ℤ)-3+(if e.2=1 then (if e.1.2.1=0 then 0 else 1)
    else (if e.1.2.2=0 then 2 else 3))

private theorem cases_edge (r : ℕ) (x y z : ℤ) (d : Fin 3) :
    incident r ((x,y,z),d) ↔
    (d=0 ∧ 0≤x ∧ x≤(r:ℤ) ∧ y=0 ∧ z=0 ∧ 0<r) ∨
    (d=1 ∧ 1≤x ∧ x≤(r:ℤ) ∧ (y=0 ∨ y= -1) ∧ z=0) ∨
    (d=2 ∧ 1≤x ∧ x≤(r:ℤ) ∧ y=0 ∧ (z=0 ∨ z= -1)) := by
  fin_cases d <;> simp [incident,inside,tip] <;> omega

theorem slot_range (r : ℕ) (e : Edge) (h : incident r e) :
    0 ≤ slot r e ∧ slot r e ≤ 5*(r:ℤ) := by
  rcases e with ⟨⟨x,y,z⟩,d⟩
  rw [cases_edge] at h
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩ <;> simp [slot] <;> (try split_ifs) <;> omega

theorem slot_inj (r : ℕ) (e f : Edge) (he : incident r e) (hf : incident r f)
    (eq : slot r e=slot r f) : e=f := by
  rcases e with ⟨⟨x,y,z⟩,d⟩
  rcases f with ⟨⟨a,b,c⟩,i⟩
  rw [cases_edge] at he hf
  rcases he with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩ <;>
    rcases hf with ⟨rfl,g⟩|⟨rfl,g⟩|⟨rfl,g⟩ <;>
    simp [slot] at eq <;> (try split_ifs at eq) <;> simp <;> omega

theorem incident_card (r : ℕ) (s : Finset Edge) (h : ∀ e∈s, incident r e) :
    s.card ≤ 5*r+1 := by
  classical
  let idx (e : Edge) := (slot r e).toNat
  have inj : Set.InjOn idx (↑s) := by
    intro a ha b hb eq
    apply slot_inj r a b (h _ ha) (h _ hb)
    have h1 := (slot_range r a (h _ ha)).1
    have h2 := (slot_range r b (h _ hb)).1
    change (slot r a).toNat=(slot r b).toNat at eq
    simpa only [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] using congrArg (fun (k : ℕ) => (k:ℤ)) eq
  have sub : s.image idx ⊆ Finset.range (5*r+1) := by
    intro v hv
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
    have he' := slot_range r e (h _ he)
    apply Finset.mem_range.mpr
    change (slot r e).toNat < 5*r+1
    have hh := Int.toNat_of_nonneg he'.1
    omega
  simpa [Finset.card_image_of_injOn inj] using Finset.card_le_card sub

def sign (b : Bool) : ℝ := if b then 1 else -1
def term (σ : Point → Bool) (e : Edge) := sign (σ e.1)*sign (σ (tip e))

theorem weight_ratio (r : ℕ) (s : Finset Edge) (σ τ : Point → Bool) (K : ℝ)
    (hK : 0≤K) (agree : ∀ p, ¬inside r p → σ p=τ p) :
    Real.exp (K*s.sum (term σ)) ≤
      Real.exp (2*K*(5*r+1))*Real.exp (K*s.sum (term τ)) := by
  classical
  let word := s.filter (incident r)
  have card : word.card ≤ 5*r+1 := incident_card r _ (fun _ h => (Finset.mem_filter.mp h).2)
  have localBound (e : Edge) : term σ e - term τ e ≤ (if incident r e then 2 else 0) := by
    by_cases h : incident r e
    · simp only [if_pos h,term,sign]; split_ifs <;> norm_num
    · have h1 := agree e.1 (fun z => h (Or.inl z))
      have h2 := agree (tip e) (fun z => h (Or.inr z))
      simp [term,h1,h2,h]
  have b := Finset.sum_le_sum (fun e (_ : e ∈ s) => localBound e)
  simp only [Finset.sum_sub_distrib,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at b
  change s.sum (term σ)-s.sum (term τ) ≤ (word.card:ℝ)*2 at b
  have bc : (word.card:ℝ) ≤ 5*(r:ℝ)+1 := by exact_mod_cast card
  rw [←Real.exp_add,Real.exp_le_exp]
  nlinarith [mul_nonneg hK (show 0≤2*(5*(r:ℝ)+1)-(s.sum (term σ)-s.sum (term τ)) by linarith)]

open FourFunctions102

noncomputable def plug (r : ℕ) (w : Cube r) (ξ : Point → Bool) (p : Point) : Bool := by
  classical
  exact if inside r p then read r w (p.1.toNat-1) else ξ p

theorem box_word_mass {ι : Type*} (exterior : Finset ι) (r : ℕ) (E : Finset Edge)
    (boundary : ι → Point → Bool) (word : Cube r) (K : ℝ) (hK : 0≤K)
    (hn : exterior.Nonempty) :
    let weight := fun i w => Real.exp (K*E.sum (term (plug r w (boundary i))))
    1/(2^r*Real.exp (2*K*(5*r+1))) ≤
      exterior.sum (fun i => weight i word)/exterior.sum (fun i => total r (weight i)) := by
  dsimp only
  apply WordMass102.marginal_word_mass exterior r (fun i w => Real.exp (K*E.sum (term (plug r w (boundary i))))) word _ (Real.exp_pos _)
  · intro i _ w
    apply weight_ratio _ _ _ _ _ hK
    intro p hp
    simp [plug,hp]
  · have pos (n : ℕ) (w : Cube n → ℝ) (hw : ∀ x, 0<w x) : 0< total n w := by
      induction n with
      | zero => exact hw ()
      | succ n ih => exact ih _ (fun x => add_pos (hw (false,x)) (hw (true,x)))
    exact Finset.sum_pos (fun _ _ => pos _ _ (fun _ => Real.exp_pos _)) hn

end Incident102


