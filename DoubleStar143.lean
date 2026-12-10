import StarOrbit142
import Mathlib.Tactic.LinearCombination

namespace DoubleStar143
open StarOrbit142 (raw raw_congr occupied vacant counts regroup grouped_raw)

abbrev Bunches := List (List Bool)
abbrev Counts := List (ℕ × ℕ)

def stats (ss : Bunches) : Counts := ss.map (fun s => (occupied s, vacant s))

variable {R B : Type*} [CommSemiring R]

/-- Enumerate every output mask on the pendant edges of every vertex. -/
def leaves (t : R) : Bunches → (Bunches → R) → R
  | [], f => f []
  | s::ss, f => raw t s (fun v => leaves t ss (fun vs => f (v::vs)))

/-- Record occupied and vacant counts in each bundle. Their sum is the
fixed number of pendant edges at that vertex. -/
def grouped (t : R) : Counts → (Counts → R) → R
  | [], g => g []
  | (i,z)::ss, g => regroup t i z
      (fun k => grouped t ss (fun vs => g ((k,i+z-k)::vs))) 0

theorem all_bunches (t : R) (ss : Bunches) (g : Counts → R) :
    leaves t ss (fun s => g (stats s)) = grouped t (stats ss) g := by
  induction ss generalizing g with
  | nil => rfl
  | cons s ss ih =>
    simp only [leaves, stats, List.map_cons, grouped]
    let h := fun k => grouped t (stats ss)
      (fun vs => g ((k,occupied s+vacant s-k)::vs))
    have hraw := raw_congr t s
      (fun v => leaves t ss (fun vs => g ((occupied v,vacant v)::stats vs)))
      (fun v => h (0+occupied v)) (by
        intro v hv
        change leaves t ss (fun vs => g ((occupied v,vacant v)::stats vs)) = h (0+occupied v)
        rw [ih (fun vs => g ((occupied v,vacant v)::vs))]
        have cv := counts v
        have cs := counts s
        have eqv : vacant v = occupied s+vacant s-occupied v := by omega
        simp [h,eqv])
    exact hraw.trans (grouped_raw t s h 0)

def lift (g : B → Counts → R) (b : B) (s : Bunches) := g b (stats s)

/-- The retained core mask b may contain any number of skeleton edges.
Its kernel evaluates their real flips. The vertical factor d sees the
mask and the occupied/vacant populations at its incident vertices. -/
def fullStep (t : R) (e : B → (B → R) → R) (d : B → Counts → R)
    (f : B → Bunches → R) (b : B) (s : Bunches) : R :=
  d b (stats s)*e b (fun c => leaves t s (f c))

def smallStep (t : R) (e : B → (B → R) → R) (d : B → Counts → R)
    (g : B → Counts → R) (b : B) (s : Counts) : R :=
  d b s*e b (fun c => grouped t s (g c))

theorem one_layer (t : R) (e : B → (B → R) → R) (d : B → Counts → R)
    (g : B → Counts → R) : fullStep t e d (lift g) = lift (smallStep t e d g) := by
  funext b s
  unfold fullStep smallStep lift
  simp only [all_bunches]

theorem arbitrary_layers (t : R) (e : B → (B → R) → R) (d : B → Counts → R)
    (g : B → Counts → R) (n : ℕ) :
    (fullStep t e d)^[n] (lift g) = lift ((smallStep t e d)^[n] g) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, one_layer]

/-- A common bridge bit changes the parity defect at both centres. -/
def sources (b : Bool) (i j : ℕ) : ℕ :=
  i+j+(i+b.toNat)%2+(j+b.toNat)%2

theorem physical_vertical (v : R) (b : Bool) (i j : ℕ) :
    v^(sources b i j) = (v^2)^(sources b i j / 2) := by
  rw [←pow_mul]
  congr 1
  cases b <;> simp only [sources, Bool.toNat_false, Bool.toNat_true] <;> omega

def bridge (w : R) (b : Bool) (f : Bool → R) :=
  if b then w*f false+f true else f false+w*f true

def vertical (v : R) (b : Bool) : Counts → R
  | (i,_)::(j,_)::[] => v^(sources b i j)
  | _ => 0

/-- Independent pendant activity t, bridge activity w and axial activity v.
Specialise to w=v=t=tanh K after the exact recursion. -/
theorem real_double_star (t w v : R) (g : Bool → Counts → R) (n : ℕ) :
    (fullStep t (bridge w) (vertical v))^[n] (lift g) =
    lift ((smallStep t (bridge w) (vertical v))^[n] g) :=
  arbitrary_layers _ _ _ _ _

section Exchange
variable {I : Type*} [Fintype I]

def twin (a : I → I → R) (f : I → I → R) (i j : I) :=
  ∑ k, ∑ l, a i k * a j l * f k l

theorem twin_swap (a : I → I → R) (f : I → I → R)
    (hf : ∀ i j, f i j=f j i) (i j : I) : twin a f i j=twin a f j i := by
  unfold twin
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [hf l k, mul_comm (a i l) (a j k)]

def blockStep (a : I → I → R) (d : Bool → I → I → R) (w : R)
    (f : Bool → I → I → R) (b : Bool) (i j : I) :=
  d b i j * bridge w b (fun c => twin a (f c) i j)

/-- Both centres have the identical pendant kernel. An exchange-symmetric
end weight needs only unordered pairs of populations, in every layer. -/
theorem every_layer_swaps (a : I → I → R) (d : Bool → I → I → R)
    (hd : ∀ b i j, d b i j=d b j i) (w : R) (f : Bool → I → I → R)
    (hf : ∀ b i j, f b i j=f b j i) (n : ℕ) :
    ∀ b i j, ((blockStep a d w)^[n] f) b i j=((blockStep a d w)^[n] f) b j i := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    intro b i j
    simp only [Function.iterate_succ_apply', blockStep]
    rw [hd b i j]
    have eqfun : (fun c => twin a (((blockStep a d w)^[n] f) c) i j) =
        (fun c => twin a (((blockStep a d w)^[n] f) c) j i) :=
      funext fun c => twin_swap _ _ (ih c) _ _
    rw [eqfun]

theorem sources_swap (b : Bool) (i j : ℕ) : sources b i j=sources b j i := by
  unfold sources
  omega
end Exchange

section Cyclotomic
variable {F : Type*} [Field F] [CharZero F]

/-- Numerator from the two independent exact order-ten enumerations. The
denominator is (u−1)^9 (u+1)^5 (u²+u+1) for one embedded support. -/
def tenthNumer (u : F) :=
  -4*u^2*(1+27*u+197*u^2+754*u^3+1825*u^4+3015*u^5+3550*u^6+
    3015*u^7+1825*u^8+754*u^9+197*u^10+27*u^11+u^12)

/-- At either primitive cubic root the numerator divided by the derivative
of the full denominator is −16u/243. -/
theorem cubic_residue (u : F) (hu : u^2+u+1=0) :
    tenthNumer u / ((u-1)^9*(u+1)^5*(2*u+1)) = -16*u/243 := by
  have hminus : u-1≠0 := by
    intro hz
    rw [sub_eq_zero.mp hz] at hu
    norm_num at hu
  have hplus : u+1≠0 := by
    intro hz
    have h : u = -1 := by linear_combination hz
    rw [h] at hu
    norm_num at hu
  have hprime : 2*u+1≠0 := by
    intro hz
    have h : (3:F)=0 := by linear_combination 4*hu-(2*u+1)*hz
    norm_num at h
  apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hminus)
    (pow_ne_zero _ hplus)) hprime) (by norm_num : (243:F)≠0)).2
  unfold tenthNumer
  linear_combination
    (32*u^14-144*u^13-892*u^12-24680*u^11-166264*u^10-542888*u^9-
     1063628*u^8-1323344*u^7-1065068*u^6-542248*u^5-165656*u^4-
     25192*u^3-924*u^2-16*u)*hu
end Cyclotomic

section Spectral
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- A trial vector y and an exact eigenvector f of a self-adjoint
operator. No positivity or diagonalizability assumption on the form. -/
theorem rayleigh_error (b : V →ₗ[F] V →ₗ[F] F) (a : V →ₗ[F] V)
    (adj : ∀ x y, b x (a y)=b (a x) y) (lam : F) (f y : V)
    (hf : a f=lam • f) :
    b y (a y)-lam*b y y =
      b (y-f) (a (y-f))-lam*b (y-f) (y-f) := by
  have left : b f (a y)=lam*b f y := by rw [adj f y,hf]; simp
  simp only [map_sub, LinearMap.sub_apply, hf, map_smul, LinearMap.smul_apply,
    smul_eq_mul, left]
  ring
end Spectral

section Mobius
variable {S : Type*} [CommRing S]

def signed : List Bool → S
  | [] => 1
  | false::s => signed s
  | true::s => -signed s

def lower : List Bool → (List Bool → S) → S
  | [], f => f []
  | false::s, f => lower s (fun a => f (false::a))
  | true::s, f => lower s (fun a => f (false::a)) + lower s (fun a => f (true::a))

theorem lower_sub (s : List Bool) (f g : List Bool → S) :
    lower s (fun a => f a-g a)=lower s f-lower s g := by
  induction s generalizing f g with
  | nil => rfl
  | cons b s ih =>
    cases b
    · exact ih _ _
    · simp only [lower, ih]
      ring

/-- Boolean lattice Möbius inversion with both signs on one side. -/
theorem signed_inversion (s : List Bool) (f : List Bool → S) :
    lower s (fun v => signed v * lower v f) = signed s * f s := by
  induction s generalizing f with
  | nil => simp [signed,lower]
  | cons b s ih =>
    cases b
    · simpa only [lower,signed] using ih (fun v => f (false::v))
    · simp only [lower,signed]
      let f₀ := fun v => f (false::v)
      let f₁ := fun v => f (true::v)
      have h : (fun v => -(signed v : S)*(lower v f₀+lower v f₁)) =
          (fun v => (0-signed v*lower v f₀)-signed v*lower v f₁) := by
        funext v
        ring
      have zero (s : List Bool) : lower s (fun _ => (0:S))=0 := by
        induction s with
        | nil => rfl
        | cons b s hs => cases b <;> simp [lower,hs]
      change lower s (fun v => signed v*lower v f₀) +
        lower s (fun v => -(signed v : S)*(lower v f₀+lower v f₁)) =
        -signed s*f₁ s
      rw [h, lower_sub, lower_sub, zero, ih f₀, ih f₁]
      ring

end Mobius

/-- Squarefree tree amplitudes have reciprocal weights d -> 1/d after
the signed zeta transform. On a nonempty subtree, d is the axial
activity of its odd-degree vertices. -/
theorem reciprocal_tree {F : Type*} [Field F] (d f : List Bool → F)
    (nz : ∀ s, d s≠0) (hf : ∀ s, f s=d s*lower s f) (s : List Bool) :
    signed s * lower s f = (d s)⁻¹ * lower s (fun a => signed a * lower a f) := by
  rw [signed_inversion, hf s]
  field_simp [nz s]
  ring

#print axioms all_bunches
#print axioms arbitrary_layers
#print axioms physical_vertical
#print axioms real_double_star
#print axioms every_layer_swaps
#print axioms cubic_residue
#print axioms rayleigh_error
#print axioms signed_inversion
#print axioms reciprocal_tree
end DoubleStar143
