import Mirror37
import Mathlib.Data.Real.Sqrt

namespace MirrorTrial37
open scoped BigOperators
open Joint36Mirror

-- Horizontal Ising/Walsh bond acts on a coefficient row by endpoint toggling.
def bond (b : ℝ) (e : Nat) (v : Nat → ℝ) (s : Nat) := v s+b*v (s ^^^ e)
noncomputable def boost (t a : ℝ) := 1+2*t*a+a^2

theorem same_edge (t a : ℝ) (e s : Nat) (v : Nat → ℝ) :
    bond t e (bond a e (bond a e v)) s =
    boost t a * bond t e v s + (2*a*(1-t^2))*v (s ^^^ e) := by
  simp [bond,boost,Nat.xor_assoc]
  ring

def layer (t : ℝ) : List (Nat × Bool) → (Nat → ℝ) → Nat → ℝ
  | [],v => v
  | (e,_)::es,v => bond t e (layer t es v)
def marked (t a : ℝ) : List (Nat × Bool) → (Nat → ℝ) → Nat → ℝ
  | [],v => v
  | (e,flag)::es,v =>
    let w:=marked t a es v
    if flag then bond t e (bond a e (bond a e w)) else bond t e w
def markedCount : List (Nat × Bool) → Nat
  | [] => 0
  | (_,b)::es => b.toNat+markedCount es

theorem layer_nonneg (t : ℝ) (ht : 0≤t) (v : Nat → ℝ) (hv : ∀ s,0≤v s)
    (es : List (Nat × Bool)) : ∀ s,0≤layer t es v s := by
  induction es with
  | nil => exact hv
  | cons z es ih =>
    rcases z with ⟨e,_flag⟩
    exact fun s => add_nonneg (ih s) (mul_nonneg ht (ih _))

theorem layers (t a : ℝ) (ht : 0≤t) (to1 : t≤1) (ha : 0≤a) (v : Nat → ℝ)
    (hv : ∀ s,0≤v s) (es : List (Nat × Bool)) :
    ∀ s, boost t a ^ markedCount es * layer t es v s ≤ marked t a es v s := by
  have B : 0≤boost t a := by unfold boost; positivity
  have one : 0≤1-t^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr to1) (by linarith : 0≤1+t)]
  induction es with
  | nil => simp [markedCount,layer,marked]
  | cons z es ih =>
    obtain ⟨e,flag⟩:=z
    intro s
    let k:=boost t a ^ markedCount es
    have hh (x) : k*bond t e (layer t es v) x ≤ bond t e (marked t a es v) x := by
      rw [bond,bond,mul_add,show k*(t*layer t es v (x ^^^ e))=t*(k*layer t es v (x ^^^ e)) by ring]
      exact add_le_add (ih _) (mul_le_mul_of_nonneg_left (ih _) ht)
    cases flag
    · simpa [markedCount,layer,marked,k] using hh s
    · have nn := le_trans (mul_nonneg (pow_nonneg B _) (layer_nonneg t ht v hv es (s ^^^ e))) (ih _)
      have z := mul_nonneg (mul_nonneg (by positivity : 0≤2*a) one) nn
      have est:= le_trans (mul_le_mul_of_nonneg_left (hh s) B) (le_add_of_nonneg_right z)
      simp only [marked,if_true,layer,markedCount,Bool.toNat_true,Nat.one_add,pow_succ]
      rw [same_edge]
      convert est using 1; dsimp [k]; ring

-- Direct physical inverse longitudinal kernel; multiply by (1-q²) per site.
def inverseEntry (q : ℝ) (x y : Bool) : ℝ := if x=y then 1 else -q
def trialPair (a : ℝ) (x y : Bool) := 1+a*sgn x*sgn y
def sumBit (f : Bool → ℝ) := f false+f true
def oneInv (q z : ℝ) := sumBit fun x => sumBit fun y => inverseEntry q x y*z
def twoInv (q a z : ℝ) := sumBit fun x => sumBit fun y => sumBit fun u => sumBit fun v =>
  inverseEntry q x u*inverseEntry q y v*trialPair a x y*trialPair a u v*z
theorem oneInv_sum (q z : ℝ) : oneInv q z=2*(1-q)*z := by
  simp [oneInv,sumBit,inverseEntry]; ring
theorem twoInv_sum (q a z : ℝ) : twoInv q a z=4*((1-q)^2+a^2*(1+q)^2)*z := by
  simp [twoInv,sumBit,inverseEntry,trialPair,sgn]; ring

-- Blocks of size one or matched disjoint pairs; each recursion enumerates
-- input/output spins independently in the physical basis.
def inverseSum (q a : ℝ) : Nat → Nat → ℝ
  | 0,n => (oneInv q)^[n] 1
  | m+1,n => twoInv q a (inverseSum q a m n)
theorem unpaired (q : ℝ) (n : Nat) : (oneInv q)^[n] 1=(2*(1-q))^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',oneInv_sum,ih,pow_succ]; ring
theorem physical_den (q a : ℝ) (m n : Nat) :
    inverseSum q a m n=(4*((1-q)^2+a^2*(1+q)^2))^m*(2*(1-q))^n := by
  induction m with
  | zero => simpa [inverseSum] using unpaired q n
  | succ m ih => rw [inverseSum,twoInv_sum,ih,pow_succ]; ring
theorem denominator (q a : ℝ) (hq : 0<q) (h1 : q<1) (m n : Nat) :
    inverseSum q a m n /(1-q^2)^(2*m+n) =
    (2/(1+q))^(2*m+n)*(1+a^2/((1-q)/(1+q))^2)^m := by
  have x : 1+q≠0 := by linarith
  have y : 1-q≠0 := by linarith
  have id : 1-q^2=(1-q)*(1+q) := by ring
  have pair : 4*((1-q)^2+a^2*(1+q)^2)/((1-q^2)^2) =
      (2/(1+q))^2*(1+a^2/((1-q)/(1+q))^2) := by
    rw [id]; field_simp [x,y]; ring
  have sing : 2*(1-q)/(1-q^2)=2/(1+q) := by rw [id]; field_simp [x,y]; ring
  rw [physical_den,pow_add,pow_mul,pow_add,pow_mul,mul_div_mul_comm,←div_pow,←div_pow,pair,sing,mul_pow]
  ring

noncomputable def opt (t : ℝ) := (1+t^2+Real.sqrt ((1-t^2)^2+4*t^4))/2
theorem opt_data (t : ℝ) (h : 0<t) (h' : t<1) :
    1<opt t ∧ (opt t-1)*(opt t-t^2)=t^4 := by
  have p : 0<t^4 := by positivity
  have d : 0≤(1-t^2)^2+4*t^4 := by positivity
  have z:=Real.sq_sqrt d
  have g:=Real.sqrt_nonneg ((1-t^2)^2+4*t^4)
  have nn : 0<1-t^2 := by nlinarith [mul_pos (sub_pos.mpr h') (by linarith : 0<1+t)]
  have strict : 1-t^2 < Real.sqrt ((1-t^2)^2+4*t^4) := by
    by_contra! fail
    have prod:=mul_nonneg (sub_nonneg.mpr fail) (by linarith : 0≤1-t^2+Real.sqrt ((1-t^2)^2+4*t^4))
    nlinarith
  constructor
  · unfold opt; linarith
  · unfold opt; nlinarith
theorem opt_bound (t v : ℝ) (ht : 0<t) (ho : t<1) :
    1+2*t^2*v+t^2*v^2 ≤ opt t*(1+v^2) := by
  obtain ⟨g,poly⟩:=opt_data t ht ho
  have id : (opt t-1)*(opt t*(1+v^2)-(1+2*t^2*v+t^2*v^2))=(opt t-1-t^2*v)^2 := by
    linear_combination v^2*poly
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (id.symm ▸ sq_nonneg _) (sub_pos.mpr g))
theorem opt_witness (t : ℝ) (ht : 0<t) (ho : t<1) :
    let a:=(opt t-1)/t
    0<a ∧ boost t a=opt t*(1+a^2/t^2) := by
  obtain ⟨g,poly⟩:=opt_data t ht ho
  dsimp
  constructor
  · exact div_pos (sub_pos.mpr g) ht
  · let v:=(opt t-1)/t^2
    have vv : t^2*v=opt t-1 := by dsimp [v]; field_simp [ne_of_gt ht]
    have av : (opt t-1)/t=t*v := by dsimp [v]; field_simp [ne_of_gt ht]; ring
    have id : (opt t-1)*(opt t*(1+v^2)-(1+2*t^2*v+t^2*v^2))=(opt t-1-t^2*v)^2 := by
      linear_combination v^2*poly
    rw [show opt t-1-t^2*v=0 by linarith] at id
    have zero := (mul_eq_zero.mp (by simpa using id : (opt t-1)*(opt t*(1+v^2)-(1+2*t^2*v+t^2*v^2))=0)).resolve_left (sub_ne_zero.mpr (ne_of_gt g))
    rw [av,show (t*v)^2/t^2=v^2 by field_simp [ne_of_gt ht]; ring]
    unfold boost
    linarith only [zero]
theorem physical_inverse_pair (q : ℝ) (x z : Bool) :
    Mirror37.weight q x false*inverseEntry q false z+
    Mirror37.weight q x true*inverseEntry q true z=(if x=z then 1-q^2 else 0) := by
  cases x <;> cases z <;> simp [Mirror37.weight,inverseEntry] <;> ring

-- Symmetric nonnegative matrix and positive eigenvector p. The actual test
-- vector is y_i=p_i*w_i, so w_i is arbitrary. This proves its Rayleigh bound.
theorem pf_energy {ι : Type*} [Fintype ι] (B : ι → ι → ℝ) (p w : ι → ℝ) (r : ℝ)
    (sym : ∀ i j,B i j=B j i) (non : ∀ i j, 0≤B i j) (hp : ∀ i,0≤p i)
    (pf : ∀ i,∑ j,B i j*p j=r*p i) :
    (∑ i,∑ j,B i j*p i*p j*(w i*w j)) ≤ r*(∑ i,(p i*w i)^2) := by
  let A (i j : ι) := B i j*p i*p j
  have pos (i j) : 0≤A i j := mul_nonneg (mul_nonneg (non i j) (hp i)) (hp j)
  have swap (i j) : A i j=A j i := by dsimp [A]; rw [sym i j]; ring
  have row (i) : ∑ j,A i j=r*(p i)^2 := by
    have h (j) : A i j=(B i j*p j)*p i := by dsimp [A]; ring
    simp_rw [h]; rw [←Finset.sum_mul,pf]; ring
  have single : (∑ i,∑ j,A i j*(w i)^2)=r*∑ i,(p i*w i)^2 := by
    simp_rw [←Finset.sum_mul,row,mul_assoc,←mul_pow]
    rw [Finset.mul_sum]
  have swapped : (∑ i,∑ j,A i j*(w j)^2)=(∑ i,∑ j,A i j*(w i)^2) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by rw [swap j i]))
  have localBound (i j) : 2*(A i j*(w i*w j))≤ A i j*(w i)^2 + A i j*(w j)^2 := by
    nlinarith [mul_nonneg (pos i j) (sq_nonneg (w i-w j))]
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun j _ => localBound i j))
  simp_rw [Finset.sum_add_distrib,←Finset.mul_sum] at total
  rw [swapped,single] at total
  change (∑ i,∑ j,A i j*(w i*w j))≤_
  linarith only [total]

end MirrorTrial37



