import Tag190

/-! Absolute summability of the tagged expansion. The mass is calculated
by replacing each terminal derivative by its modulus before propagation. -/
namespace Stream190
open Order190 Dynamics190 Flip190 Tag190 Finset Filter
open scoped BigOperators Topology
noncomputable section
variable {V : Type*} [DecidableEq V]
local notation "Ω" => V → Bool
local notation "𝓕" => (V → Bool) → ℝ
local notation "𝓓" => V → (V → Bool) → ℝ

def word (p : 𝓓) : List V → (𝓕) → (𝓕)
  | [], f => f
  | i::l, f => reset p i (word p l f)

def prop (p : 𝓓) : List V → (𝓓) → (𝓓)
  | [], F => F
  | i::l, F => pass p i (prop p l F)

def source (p : 𝓓) : List V → (𝓓) → ℝ
  | [], _ => 0
  | i::l, F => (1-p i topSpin)*prop p l F i topSpin + source p l F

def history (l : ℕ → List V) : ℕ → List V
  | 0 => []
  | n+1 => l n ++ history l n

def value (p : 𝓓) (l : ℕ → List V) (f : 𝓕) (n : ℕ) :=
  word p (history l n) f topSpin

def channel (p : 𝓓) (l : ℕ → List V) (F : 𝓓) (n : ℕ) :=
  source p (l n) (prop p (history l n) F)

def mass (p : 𝓓) (l : ℕ → List V) (A : Finset V) :=
  channel p l (fun i σ => |grad (parity A) i σ|)

variable (p : V → (V → Bool) → ℝ)

theorem propagate (a : List V) (f : 𝓕) :
    grad (word p a f) = prop p a (grad f) := by
  induction a with
  | nil => rfl
  | cons i a h => rw [word,prop,interchange,h]

theorem launch (a : List V) (f : 𝓕) :
    source p a (grad f) = f topSpin - word p a f topSpin := by
  induction a with
  | nil => simp [source,word]
  | cons i a h =>
    rw [source,h,←propagate,word,reset,grad,mix]
    have e : Function.update (topSpin : Ω) i true=topSpin := by
      exact Function.update_eq_self i topSpin
    rw [e]
    ring

theorem append (a b : List V) (f : 𝓕) :
    word p (a++b) f=word p a (word p b f) := by
  induction a with
  | nil => rfl
  | cons i a h =>
    change reset p i (word p (a++b) f) = reset p i (word p a (word p b f))
    rw [h]

variable (l : ℕ → List V)

theorem step (f : 𝓕) (n : ℕ) :
    channel p l (grad f) n = value p l f n - value p l f (n+1) := by
  rw [channel,←propagate,launch,value,value,history,append]

theorem modulus (A : Finset V) (n : ℕ) :
    mass p l A n = value p l (field A) n - value p l (field A) (n+1) := by
  simp only [mass,exact_modulus,step]

theorem finite (A : Finset V) (m : ℕ) :
    (∑ n ∈ range m, mass p l A n) + value p l (field A) m = A.card := by
  induction m with
  | zero => simp [value,history,word,field,topSpin,spin]
  | succ m ih => rw [sum_range_succ,modulus]; linarith

theorem sum_mass (A : Finset V) {x : ℝ}
    (limit : Tendsto (value p l (field A)) atTop (𝓝 x)) :
    Tendsto (fun m => ∑ n ∈ range m, mass p l A n) atTop (𝓝 ((A.card:ℝ)-x)) := by
  have e (m : ℕ) : (∑ n ∈ range m, mass p l A n) = A.card - value p l (field A) m :=
    eq_sub_of_add_eq (finite p l A m)
  simp_rw [e]
  exact (tendsto_const_nhds (x:=(A.card:ℝ))).sub limit

variable {p}

theorem positive (hp : regular p) (a : List V) {F : 𝓓} (h : ∀ i σ, 0≤F i σ) :
    ∀ i σ, 0≤prop p a F i σ := by
  induction a with
  | nil => exact h
  | cons i a ih => rw [prop]; exact pass_positive hp i ih

theorem source_positive (hp : regular p) (a : List V) {F : 𝓓} (h : ∀ i σ, 0≤F i σ) :
    0 ≤ source p a F := by
  induction a with
  | nil => exact le_rfl
  | cons i a ih =>
    rw [source]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hp.1 _ _).2) (positive hp a h i _)) ih

theorem legitimate (hp : regular p) (A : Finset V) (n : ℕ) : 0 ≤ mass p l A n :=
  source_positive hp _ (positive hp _ (fun _ _ => abs_nonneg _))

theorem word_rise (hp : regular p) (a : List V) {f : 𝓕} (hf : rising f) :
    rising (word p a f) := by
  induction a with
  | nil => exact hf
  | cons i a h =>
    intro σ τ u
    rw [word,reset,reset]
    exact mix_order (h (change u i (fun x => x))) (h (change u i (fun x => x)))
      (h (change (fun _ x => x : below τ τ) i (fun _ => rfl)))
      (hp.1 i σ).1 (hp.1 i σ).2 (hp.2.1 i u)

theorem word_odd (hp : regular p) (a : List V) {f : 𝓕} (hf : antisym f) :
    antisym (word p a f) := by
  induction a with
  | nil => exact hf
  | cons i a h =>
    intro σ
    have r (b : Bool) : Function.update (reverseSpin σ) i b =
        reverseSpin (Function.update σ i (!b)) := by
      funext j
      by_cases u : j=i
      · subst j; simp [reverseSpin]
      · simp [reverseSpin,u]
    rw [word,reset,hp.2.2,r,r,h,h,reset]
    simp only [Bool.not_false,Bool.not_true,mix]
    ring

theorem field_nonnegative (hp : regular p) (A : Finset V) (m : ℕ) :
    0≤value p l (field A) m := by
  have h : word p (history l m) (field A) (reverseSpin topSpin) ≤
      word p (history l m) (field A) topSpin :=
    word_rise hp _ (field_rise A) (fun _ _ => rfl)
  rw [word_odd hp _ (reverse_field A)] at h
  unfold value
  linarith

theorem absolute (hp : regular p) (A : Finset V) :
    Summable (mass p l A) ∧ (∀ m, (∑ n ∈ range m, mass p l A n) ≤ A.card) := by
  have b (m : ℕ) : (∑ n ∈ range m, mass p l A n) ≤ A.card := by
    linarith [finite p l A m,field_nonnegative l hp A m]
  exact ⟨summable_of_sum_range_le (legitimate l hp A) b,b⟩

#print axioms propagate
#print axioms launch
#print axioms step
#print axioms modulus
#print axioms finite
#print axioms sum_mass
#print axioms positive
#print axioms source_positive
#print axioms legitimate
#print axioms word_rise
#print axioms word_odd
#print axioms field_nonnegative
#print axioms absolute
end
end Stream190
