import Excess47
namespace Reciprocal48

-- Sum over all intermediate bit strings, with one horizontal spin layer
-- on either side. Strings are represented by their head and remaining bits.
def spinSum : ℕ → (List Bool → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => spinSum n (fun t => f (false::t)) + spinSum n (fun t => f (true::t))

theorem pull (n : ℕ) (c : ℝ) (f : List Bool → ℝ) :
    spinSum n (fun t => c*f t)=c*spinSum n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [spinSum, ih]; ring

def bond (q : ℝ) (a b : Bool) : ℝ := if a=b then 1 else q
def kernel : List ℝ → List Bool → List Bool → ℝ
  | q::qs, a::as', b::bs => bond q a b * kernel qs as' bs
  | _, _, _ => 1
def scale (qs : List ℝ) : ℝ := (qs.map (fun q => 1-q^2)).prod

theorem contraction (qs : List ℝ) (a b : List Bool)
    (ha : a.length=qs.length) (hb : b.length=qs.length) :
    spinSum qs.length (fun s => kernel (qs.map Neg.neg) a s * kernel qs s b)
      = if a=b then scale qs else 0 := by
  induction qs generalizing a b with
  | nil =>
    cases a <;> cases b <;> simp_all [spinSum,kernel,scale]
  | cons q qs ih =>
    cases a with
    | nil => simp at ha
    | cons a rest =>
      cases b with
      | nil => simp at hb
      | cons b tail =>
        simp only [List.length_cons,Nat.succ.injEq] at ha hb
        have step := ih rest tail ha hb
        let G := fun t => kernel (qs.map Neg.neg) rest t * kernel qs t tail
        have part (bit : Bool) :
            spinSum qs.length (fun t => kernel ((-q)::qs.map Neg.neg) (a::rest) (bit::t) *
              kernel (q::qs) (bit::t) (b::tail)) =
            (bond (-q) a bit * bond q bit b) * spinSum qs.length G := by
          simpa only [kernel, mul_mul_mul_comm] using
            (pull qs.length (bond (-q) a bit * bond q bit b) G)
        change spinSum qs.length _ + spinSum qs.length _ = _
        simp only [List.map_cons]
        rw [part false,part true]
        change spinSum qs.length G = _ at step
        rw [step]
        cases a <;> cases b <;> by_cases e : rest=tail <;>
          simp [bond,scale,e] <;> ring

-- Intertwining for the actual diagonal weight functions d and 1/d.
theorem reverse_state {ι : Type*} (vp vm : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (c lam : ℝ) (f d : ι → ℝ) (hn : lam ≠ 0) (hd : ∀ i, d i ≠ 0)
    (inv : vm (vp f) = c • f) (eig : ∀ i, d i * vp f i = lam * f i) :
    ∀ i, (vm (fun j => f j / d j)) i / d i = (c/lam)*(f i/d i) := by
  have eqn : vp f = lam • (fun j => f j / d j) := by
    funext i
    change vp f i = lam * (f i / d i)
    field_simp [hd i]
    linarith [eig i]
  rw [eqn, map_smul] at inv
  intro i
  have h := congrFun inv i
  change lam * vm (fun j => f j / d j) i = c * f i at h
  field_simp [hn,hd i]
  linear_combination d i * h
end Reciprocal48

