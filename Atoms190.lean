import Stream190

/-! Expanding the tagged-site rule to a list, one summand per choice,
before any addition or grouping. All variables may be on an infinite graph. -/
namespace Atoms190
open Order190 Dynamics190 Flip190 Tag190 Stream190 Finset Filter
open scoped BigOperators Topology
noncomputable section
variable {V : Type*} [DecidableEq V]
local notation "Ω" => V → Bool
local notation "𝓓" => V → (V → Bool) → ℝ

def times (a : ℝ) (L : List ℝ) := L.map (fun x => a*x)

theorem total (a : ℝ) (L : List ℝ) : (times a L).sum = a*L.sum := by
  induction L with
  | nil => simp [times]
  | cons x L h => simp only [times,List.map_cons,List.sum_cons,mul_add]; rw [←h]; rfl

theorem absolute_times {a : ℝ} (ha : 0≤a) (L : List ℝ) :
    (times a L).map abs=times a (L.map abs) := by
  induction L with
  | nil => rfl
  | cons x L h =>
    unfold times at h ⊢
    simp only [List.map_cons,h,abs_mul,abs_of_nonneg ha]

def paths (p : 𝓓) : List V → (𝓓) → V → (Ω) → List ℝ
  | [], F, v, σ => [F v σ]
  | i::a, F, v, σ =>
    let b := p i (Function.update σ v true)
    let c := p i (Function.update σ v false)
    if i=v then times (b-c) (paths p a F v σ)
    else times (1-b) (paths p a F v (Function.update σ i false)) ++
         times b (paths p a F v (Function.update σ i true)) ++
         times (b-c) (paths p a F i (Function.update σ v false))

def inject (p : 𝓓) (b : List V) : List V → (𝓓) → List ℝ
  | [], _ => []
  | i::a, F =>
    times (1-p i topSpin) (paths p (a++b) F i topSpin) ++ inject p b a F

def terms (p : 𝓓) (l : ℕ → List V) (A : Finset V) (m : ℕ) :=
  inject p (history l m) (l m) (grad (parity A))

variable (p : V → (V → Bool) → ℝ)

theorem paths_sum (a : List V) (F : 𝓓) (v : V) (σ : Ω) :
    (paths p a F v σ).sum=prop p a F v σ := by
  induction a generalizing v σ with
  | nil => simp [paths,prop]
  | cons i a h =>
    by_cases e : i=v <;> simp [paths,prop,pass,e,total,h,add_assoc]

theorem prop_append (a b : List V) (F : 𝓓) :
    prop p (a++b) F=prop p a (prop p b F) := by
  induction a with
  | nil => rfl
  | cons i a h =>
    change pass p i (prop p (a++b) F) = pass p i (prop p a (prop p b F))
    rw [h]

theorem inject_sum (a b : List V) (F : 𝓓) :
    (inject p b a F).sum = source p a (prop p b F) := by
  induction a with
  | nil => simp [inject,source]
  | cons i a h =>
    rw [inject,List.sum_append,total,paths_sum,prop_append,h,source]

variable (l : ℕ → List V)

theorem exact_step (A : Finset V) (m : ℕ) :
    (terms p l A m).sum = value p l (parity A) m-value p l (parity A) (m+1) := by
  rw [terms,inject_sum,←channel,Stream190.step]

variable {p}
theorem paths_abs (hp : regular p) (a : List V) (F : 𝓓) (v : V) (σ : Ω) :
    (paths p a F v σ).map abs = paths p a (fun i τ => |F i τ|) v σ := by
  induction a generalizing v σ with
  | nil => rfl
  | cons i a h =>
    obtain ⟨x,y,z⟩ := weights hp i v σ
    by_cases e : i=v
    · rw [paths,paths]
      dsimp only
      rw [if_pos e,if_pos e,absolute_times z,h]
    · rw [paths,paths]
      dsimp only
      rw [if_neg e,if_neg e,List.map_append,List.map_append,
          absolute_times y,absolute_times x,absolute_times z,h,h,h]

theorem inject_abs (hp : regular p) (a b : List V) (F : 𝓓) :
    (inject p b a F).map abs = inject p b a (fun i σ => |F i σ|) := by
  induction a with
  | nil => rfl
  | cons i a h =>
    rw [inject,inject,List.map_append,absolute_times (sub_nonneg.mpr (hp.1 i _).2),
        paths_abs hp,h]

theorem abs_mass (hp : regular p) (A : Finset V) (m : ℕ) :
    ((terms p l A m).map abs).sum = mass p l A m := by
  rw [terms,inject_abs hp,inject_sum]
  rfl

theorem exact_mass (hp : regular p) (A : Finset V) (m : ℕ) :
    (∑ k ∈ range m, ((terms p l A k).map abs).sum) + value p l (field A) m = A.card := by
  simp only [abs_mass l hp,Stream190.finite]

theorem absolute (hp : regular p) (A : Finset V) :
    Summable (fun m => ((terms p l A m).map abs).sum) ∧
    (∀ m, (∑ k ∈ range m, ((terms p l A k).map abs).sum) ≤ A.card) := by
  simp only [abs_mass l hp]
  exact Stream190.absolute l hp A

theorem norm_list (L : List ℝ) : |L.sum| ≤ (L.map abs).sum := by
  induction L with
  | nil => simp
  | cons x L h =>
    rw [List.sum_cons,List.map_cons,List.sum_cons]
    exact (abs_add _ _).trans (add_le_add le_rfl h)

theorem representation (hp : regular p) (A : Finset V) {u : ℝ}
    (limit : Tendsto (value p l (parity A)) atTop (𝓝 u)) :
    HasSum (fun m => (terms p l A m).sum) (1-u) := by
  have hs : Summable (fun m => (terms p l A m).sum) :=
    summable_abs_iff.mp (summable_of_sum_range_le (fun _ => abs_nonneg _)
      (fun m => (sum_le_sum (fun k _ => norm_list (terms p l A k))).trans
         ((absolute l hp A).2 m)))
  have e (m : ℕ) : (∑ k ∈ range m, (terms p l A k).sum)=1-value p l (parity A) m := by
    induction m with
    | zero => simp [value,history,word,parity,topSpin,spin]
    | succ n h => rw [sum_range_succ,h,exact_step]; ring
  have goal : (∑' m, (terms p l A m).sum) = 1-u := by
    apply tendsto_nhds_unique hs.hasSum.tendsto_sum_nat
    simp_rw [e]
    exact (tendsto_const_nhds (x:=(1:ℝ))).sub limit
  exact goal ▸ hs.hasSum

#print axioms norm_list
#print axioms representation
#print axioms total
#print axioms absolute_times
#print axioms paths_sum
#print axioms prop_append
#print axioms inject_sum
#print axioms exact_step
#print axioms paths_abs
#print axioms inject_abs
#print axioms abs_mass
#print axioms exact_mass
#print axioms absolute
end
end Atoms190
