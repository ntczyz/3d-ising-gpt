import Collar130
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace ShellJet130
open scoped BigOperators
open PowerSeries
noncomputable section
variable {F : Type} [Field F]

-- The inverse formal series is well-defined as a multiplicative inverse under h1,h2.
theorem quotient_jet (N1 Q1 N2 Q2 : PowerSeries F) (n : Nat)
    (h1 : constantCoeff F Q1≠0) (h2 : constantCoeff F Q2≠0)
    (cross : ∀ k≤n,coeff F k (N1*Q2-N2*Q1)=0) :
    ∀ k≤n,coeff F k (N1*Q1⁻¹)=coeff F k (N2*Q2⁻¹) := by
  intro k hk
  have factor : N1*Q1⁻¹-N2*Q2⁻¹ = (N1*Q2-N2*Q1)*(Q1⁻¹*Q2⁻¹) := by
    calc
      _ = N1*Q1⁻¹*(Q2*Q2⁻¹)-N2*Q2⁻¹*(Q1*Q1⁻¹) := by
        rw [PowerSeries.mul_inv_cancel _ h1,PowerSeries.mul_inv_cancel _ h2,mul_one,mul_one]
      _ = _ := by ring
  apply sub_eq_zero.mp
  rw [←map_sub,factor,coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  have h := Finset.mem_antidiagonal.mp hp
  rw [cross p.1 (by omega),zero_mul]

-- Weighted finite configuration polynomial, regarded as a formal series.
def mass {A : Type} [Fintype A] (e : A → Nat) (a : A → F) : PowerSeries F :=
  ∑ x,C F (a x)*X^(e x)

theorem coeff_mass {A : Type} [Fintype A] (e : A → Nat) (a : A → F) (k : Nat) :
    coeff F k (mass e a) = ∑ x,if k=e x then a x else 0 := by
  classical
  unfold mass
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [coeff_C_mul,coeff_X_pow]
  split <;> simp

theorem mass_mul {A B : Type} [Fintype A] [Fintype B]
    (e : A → Nat) (f : B → Nat) (a : A → F) (b : B → F) :
    mass e a * mass f b =
      mass (fun p : A×B => e p.1+f p.2) (fun p => a p.1*b p.2) := by
  classical
  unfold mass
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [map_mul,pow_add]
  ring

theorem mass_sub {A : Type} [Fintype A] (e : A → Nat) (a b : A → F) :
    mass e a-mass e b=mass e (fun x => a x-b x) := by
  unfold mass
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_sub,sub_mul]

-- Only low-energy configurations must have energy-preserving, sign-reversing partners.
theorem cancel_shells {T : Type} [Fintype T] (E : T → Nat) (v : T → F)
    (n : Nat) (swap : T → T) (inv : Function.Involutive swap) (two : (2:F)≠0)
    (low : ∀ p, E p≤n → E (swap p)=E p ∧ v (swap p) = -v p) :
    ∀ k≤n,coeff F k (mass E v)=0 := by
  classical
  intro k hk
  rw [coeff_mass]
  let t := fun x => if k=E x then v x else 0
  change (∑ x,t x)=0
  have neg : ∀ x,t x = -t (swap x) := by
    intro x
    by_cases h : k=E x
    · have ⟨energy,flip⟩ := low x (h ▸ hk)
      simp [t,energy,flip,h]
    · have hn : k≠E (swap x) := by
        intro eqn
        have ⟨energy,_⟩ := low (swap x) (eqn ▸ hk)
        rw [inv] at energy
        exact h (eqn.trans energy.symm)
      simp [t,h,hn]
  have eqn : (∑ x,t x) = -∑ x,t x := by
    rw [←Finset.sum_neg_distrib]
    exact Fintype.sum_equiv (⟨swap,swap,inv,inv⟩ : T ≃ T) _ _ neg
  have dz : (2:F)*(∑ x,t x)=0 := by
    rw [two_mul,←sub_neg_eq_add,←eqn,sub_self]
  exact (mul_eq_zero.mp dz).resolve_left two

-- Two boxes may use different finite configuration spaces, energies and exterior factors.
theorem finite_quotient {A B : Type} [Fintype A] [Fintype B]
    (e : A → Nat) (f : B → Nat) (a o : A → F) (b v : B → F) (n : Nat)
    (swap : A×B → A×B) (inv : Function.Involutive swap) (two : (2:F)≠0)
    (low : ∀ p : A×B, e p.1+f p.2≤n →
      e (swap p).1+f (swap p).2=e p.1+f p.2 ∧
      a (swap p).1*b (swap p).2*(o (swap p).1-v (swap p).2)=
        -(a p.1*b p.2*(o p.1-v p.2)))
    (h1 : constantCoeff F (mass e a)≠0) (h2 : constantCoeff F (mass f b)≠0) :
    ∀ k≤n, coeff F k (mass e (fun x => a x*o x)*(mass e a)⁻¹)=
      coeff F k (mass f (fun y => b y*v y)*(mass f b)⁻¹) := by
  apply quotient_jet _ _ _ _ n h1 h2
  rw [mul_comm (mass f (fun y => b y*v y)) (mass e a),mass_mul,mass_mul,mass_sub]
  have hfun : (fun p : A×B => a p.1*o p.1*b p.2-a p.1*(b p.2*v p.2)) =
      (fun p => a p.1*b p.2*(o p.1-v p.2)) := by funext p; ring
  rw [hfun]
  exact cancel_shells _ _ n swap inv two low

section Spin
open Collar130
variable {V : Type} [Fintype V] [DecidableEq V]

def edgeEnergy (edges : List (V×V)) (s : Spins V) :=
  (edges.map (fun e => cut (s e.1) (s e.2))).sum

theorem pair_cost (edges : List (V×V)) (q s : Spins V) :
    costAll edges q s=edgeEnergy edges s+edgeEnergy edges (partner q s) := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    simp only [edgeEnergy,costAll,List.map_cons,List.sum_cons] at *
    rw [ih]
    rcases e with ⟨a,b⟩
    simp only [cost,partner]
    omega

def overlap (p : Spins V×Spins V) : Spins V := partner p.1 p.2

private theorem decode_pair (p : Spins V×Spins V) : partner (overlap p) p.1=p.2 := by
  funext v
  cases h : p.1 v <;> cases k : p.2 v <;> simp [partner,overlap,h,k]

private theorem encode_pair (q s : Spins V) : overlap (s,partner q s)=q := by
  funext v
  cases h : q v <;> cases k : s v <;> simp [partner,overlap,h,k]

-- The shell color and interior are selected from the overlap, which the swap preserves.
def exchange (I : Spins V → Spins V) (c : Spins V → Bool)
    (p : Spins V×Spins V) : Spins V×Spins V :=
  let q := overlap p
  let s := sw (I q) (c q) q p.1
  (s,partner q s)

theorem exchange_involutive (I : Spins V → Spins V) (c : Spins V → Bool) :
    Function.Involutive (exchange I c) := by
  intro p
  simp only [exchange,encode_pair]
  have twice := (relabel (I (overlap p)) (overlap p) (c (overlap p))).left_inv p.1
  change sw _ _ _ (sw _ _ _ p.1)=p.1 at twice
  rw [twice,decode_pair]

-- An exterior factor may depend arbitrarily on spins outside the selected interior.
def Exterior {T : Type} (i : Spins V) (f : Spins V → T) :=
  ∀ s t, (∀ x,i x=false → s x=t x) → f s=f t

private theorem outside_fixed (I : Spins V → Spins V) (c : Spins V → Bool)
    (p : Spins V×Spins V) (x : V) (outside : I (overlap p) x=false) :
    (exchange I c p).1 x=p.1 x ∧ (exchange I c p).2 x=p.2 x := by
  have d := congrFun (decode_pair p) x
  simpa [exchange,sw,outside,partner] using
    (show p.1 x=p.1 x ∧ partner (overlap p) p.1 x=p.2 x from ⟨rfl,d⟩)

-- Actual Ising cut energy and endpoint spin products; the remaining input to be
-- supplied by each box geometry is that every low-energy pair admits the chosen collar.
theorem spin_quotient (edges : List (V×V)) (i j : V) (n : Nat)
    (I : Spins V → Spins V) (c : Spins V → Bool)
    (inside : ∀ q,I q i=true ∧ I q j=true)
    (d1 d2 : Spins V → Nat) (w1 w2 : Spins V → F)
    (exterior : ∀ q,Exterior (I q) d1 ∧ Exterior (I q) d2 ∧
      Exterior (I q) w1 ∧ Exterior (I q) w2)
    (sep : ∀ p : Spins V×Spins V,
      (edgeEnergy edges p.1+d1 p.1)+(edgeEnergy edges p.2+d2 p.2)≤n →
      ∀ e∈edges,I (overlap p) e.1≠I (overlap p) e.2 →
        overlap p e.1=c (overlap p) ∨ overlap p e.2=c (overlap p))
    (h1 : constantCoeff F (mass (fun s => edgeEnergy edges s+d1 s) w1)≠0)
    (h2 : constantCoeff F (mass (fun s => edgeEnergy edges s+d2 s) w2)≠0)
    (two : (2:F)≠0) :
    let o := fun s : Spins V => (src (s i) (s j) : F)
    let e := fun s => edgeEnergy edges s+d1 s
    let f := fun s => edgeEnergy edges s+d2 s
    ∀ k≤n,coeff F k (mass e (fun s => w1 s*o s)*(mass e w1)⁻¹)=
      coeff F k (mass f (fun s => w2 s*o s)*(mass f w2)⁻¹) := by
  dsimp only
  apply finite_quotient _ _ _ _ _ _ n (exchange I c) (exchange_involutive I c) two _ h1 h2
  intro p low
  let q := overlap p
  have first : ∀ x,I q x=false → (exchange I c p).1 x=p.1 x :=
    fun x hx => (outside_fixed I c p x hx).1
  have second : ∀ x,I q x=false → (exchange I c p).2 x=p.2 x :=
    fun x hx => (outside_fixed I c p x hx).2
  obtain ⟨ed1,ed2,ew1,ew2⟩ := exterior q
  have recov : partner q p.1=p.2 := decode_pair p
  have E := preserves (I q) q p.1 (c q) edges (sep p low)
  rw [pair_cost,pair_cost,recov] at E
  change edgeEnergy edges (exchange I c p).1+edgeEnergy edges (exchange I c p).2=_ at E
  constructor
  · rw [ed1 (exchange I c p).1 p.1 first,ed2 (exchange I c p).2 p.2 second]
    omega
  · rw [ew1 _ _ first,ew2 _ _ second]
    have h := sign_swap (I q) q p.1 (c q) i j (inside q).1 (inside q).2
    unfold diff at h
    rw [recov] at h
    change src ((exchange I c p).1 i) ((exchange I c p).1 j) -
      src ((exchange I c p).2 i) ((exchange I c p).2 j) = _ at h
    have val := congrArg (fun z : ℤ => (z : F)) h
    simp only [Int.cast_sub,Int.cast_neg] at val
    rw [val,mul_neg]

end Spin

end
end ShellJet130
