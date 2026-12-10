import ChargeScan144
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace ChargeScan144.Iso
abbrev Pol := List ℤ
abbrev Sparse := List (ℕ × ℤ)

structure Certificate where
  d : Pol
  inv : Array (Array Pol)
  a : Array (Array Sparse)
  deriving Inhabited, Lean.FromJson

def cert : Certificate :=
  ((Lean.Json.parse (include_str "ChargeScan144IsoInverse.json")).bind Lean.fromJson?).toOption.getD default

def add : Pol → Pol → Pol
  | [], p => p
  | p, [] => p
  | x::xs, y::ys => (x+y)::add xs ys

def eval {R : Type*} [CommRing R] (q : R) : Pol → R
  | [] => 0
  | h::t => (h:R)+q*eval q t

theorem eval_add {R : Type*} [CommRing R] (q : R) (a b : Pol) :
    eval q (add a b)=eval q a+eval q b := by
  induction a generalizing b with
  | nil => simp [eval,add]
  | cons h t ih => cases b <;> (simp [add,eval,ih]; try ring)

def scale (z : ℤ) (p : Pol) := p.map (z*·)
def mon (k : ℕ) (p : Pol) := List.replicate k 0 ++ p
theorem eval_scale {R : Type*} [CommRing R] (q : R) (c : ℤ) (p : Pol) :
    eval q (scale c p)=(c:R)*eval q p := by
  induction p with
  | nil => simp [scale,eval]
  | cons a p ih => simp only [scale,List.map_cons,eval,Int.cast_mul]
                   change _+q*eval q (scale c p)=_
                   rw [ih]; ring

theorem eval_mon {R : Type*} [CommRing R] (q : R) (k : ℕ) (p : Pol) :
    eval q (mon k p)=q^k*eval q p := by
  induction k with
  | zero => simp [mon]
  | succ k ih => simp only [mon,List.replicate_succ,List.cons_append,eval,Int.cast_zero,zero_add]
                 change q*eval q (mon k p)=_
                 rw [ih,pow_succ]; ring

def sparseEval {R : Type*} [CommRing R] (q : R) (a : Sparse) : R :=
  (a.map fun t => (t.2:R)*q^t.1).sum

def mulSparse (p : Pol) : Sparse → Pol
  | [] => []
  | (i,c)::s => add (mon i (scale c p)) (mulSparse p s)

theorem eval_sparse {R : Type*} [CommRing R] (q : R) (p : Pol) (a : Sparse) :
    eval q (mulSparse p a)=eval q p*sparseEval q a := by
  induction a with
  | nil => simp [mulSparse,eval,sparseEval]
  | cons w a ih =>
    rcases w with ⟨i,c⟩
    simp only [mulSparse,eval_add,eval_mon,eval_scale,ih,sparseEval,List.map_cons,List.sum_cons]
    ring

def rowProduct (i j : ℕ) : ℕ → Pol
  | 0 => []
  | k+1 => add (mulSparse ((cert.inv[i]!)[k]!) ((cert.a[k]!)[j]!)) (rowProduct i j k)

theorem eval_product {R : Type*} [CommRing R] (q : R) (i j n : ℕ) :
    eval q (rowProduct i j n) = ∑ k ∈ Finset.range n,
      eval q ((cert.inv[i]!)[k]!)*sparseEval q ((cert.a[k]!)[j]!) := by
  induction n with
  | zero => simp [rowProduct,eval]
  | succ n ih => simp only [rowProduct,eval_add,eval_sparse,ih,Finset.sum_range_succ]; ring

def eqPol (a b : Pol) : Bool := (add a (scale (-1) b)).all (· == 0)
theorem eqPol_sound {R : Type*} [CommRing R] (q : R) (a b : Pol) (ok : eqPol a b=true) :
    eval q a=eval q b := by
  have zeros (p : Pol) (hp : p.all (· == 0)=true) : eval q p=0 := by
    induction p with
    | nil => rfl
    | cons h p ih =>
      simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at hp
      rw [eval,hp.1,ih hp.2]; simp
  have h := zeros _ ok
  rw [eval_add,eval_scale] at h
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h)

def boundaryEnergy (f spins : ℕ) : ℤ :=
  (List.range 64).foldl (fun d i =>
    if ((f >>> i)%2)==0 then d else
      [i-1,i+1,i-8,i+8].foldl (fun d k =>
        if ((f >>> k)%2)==1 then d else
        d+if ((spins >>> i)%2)==((spins >>> k)%2) then 1 else -1) d) 0

def orientedWords := reps.map placements

/-- Coefficients assembled directly from each placement's B,C masks.
The row multiplier is q^(5+max(0,-d)); c^{|B|} is removed by column. -/
def fromLattice (i j : ℕ) : Pol :=
  let (f,spins) := configs[i]!
  let d := boundaryEnergy f spins
  let m : ℤ := 5+max 0 (-d)
  (orientedWords[j]!).foldl (fun p bc =>
    let changed := f ^^^ bc.2
    if (changed &&& bc.1)!=changed then p else
      let h := pop changed
      let z : ℤ := if (pop (spins &&& bc.1))%2=0 then 1 else -1
      let zz := if h%2=0 then -z else z
      add p (add (mon (m-h).toNat [z]) (mon (m-h+d).toNat [zz]))) []

set_option maxRecDepth 100000 in
theorem matches_lattice : ∀ i j : Fin 75, eqPol (fromLattice i.val j.val)
    (mulSparse [1] ((cert.a[i.val]!)[j.val]!))=true := by native_decide

def shiftOne : Pol → Pol
  | [] => []
  | c::t => let y := shiftOne t; add [c] (add y (0::y))

theorem eval_shift {R : Type*} [CommRing R] (q : R) (p : Pol) :
    eval q (shiftOne p)=eval (q+1) p := by
  induction p with
  | nil => rfl
  | cons c p ih => simp only [shiftOne,eval_add,eval,ih,Int.cast_zero]; ring

def posCheck (p : Pol) := p.all (fun c => decide (0≤c)) && p.any (fun c => decide (0<c))

theorem pos_sound (x : ℝ) (hx : 0<x) (p : Pol) (ok : posCheck p=true) :
    0<eval x p := by
  have nonneg (a : Pol) (ha : a.all (fun c => decide (0≤c))=true) : 0≤eval x a := by
    induction a with
    | nil => simp [eval]
    | cons h t ih =>
      simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ha
      have hh : (0:ℝ)≤h := by exact_mod_cast ha.1
      exact add_nonneg hh (mul_nonneg hx.le (ih ha.2))
  induction p with
  | nil => simp [posCheck] at ok
  | cons h t ih =>
    simp only [posCheck,List.all_cons,List.any_cons,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq] at ok
    have hh : (0:ℝ)≤h := by exact_mod_cast ok.1.1
    rcases ok.2 with pos|tail
    · have hpos : (0:ℝ)<h := by exact_mod_cast pos
      exact add_pos_of_pos_of_nonneg hpos (mul_nonneg hx.le (nonneg t ok.1.2))
    · apply add_pos_of_nonneg_of_pos hh
      apply mul_pos hx
      exact ih (by simpa only [posCheck,Bool.and_eq_true] using And.intro ok.1.2 tail)

set_option maxRecDepth 100000 in
theorem full_certificate : ∀ i j : Fin 75,
    eqPol (rowProduct i.val j.val 75) (if i=j then cert.d else [])=true := by native_decide

theorem strictly_positive (q : ℝ) (hq : 1<q) : 0<eval q cert.d := by
  have checked : posCheck (shiftOne cert.d)=true := by native_decide
  have h := pos_sound (q-1) (by linarith) _ checked
  rw [eval_shift, sub_add_cancel] at h
  exact h

def rawMatrix {R : Type*} [CommRing R] (q : R) : Matrix (Fin 75) (Fin 75) R :=
  fun i j => sparseEval q ((cert.a[i.val]!)[j.val]!)
def inverseNumer {R : Type*} [CommRing R] (q : R) : Matrix (Fin 75) (Fin 75) R :=
  fun i j => eval q ((cert.inv[i.val]!)[j.val]!)

theorem left_inverse_polynomial {R : Type*} [CommRing R] (q : R) :
    inverseNumer q * rawMatrix q = (eval q cert.d) • (1 : Matrix (Fin 75) (Fin 75) R) := by
  ext i j
  have rel := eqPol_sound q _ _ (full_certificate i j)
  rw [eval_product] at rel
  simp only [Matrix.mul_apply, inverseNumer, rawMatrix, Matrix.smul_apply, smul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun k => eval q ((cert.inv[i.val]!)[k]!)*
      sparseEval q ((cert.a[k]!)[j.val]!))]
  by_cases h : i=j <;> simp [h,eval,Matrix.one_apply] at rel ⊢ <;> exact rel

theorem lattice_eval {R : Type*} [CommRing R] (q : R) (i j : Fin 75) :
    eval q (fromLattice i.val j.val) = rawMatrix q i j := by
  have h := eqPol_sound q _ _ (matches_lattice i j)
  simpa [eval_sparse,eval,rawMatrix] using h

theorem no_kernel {F : Type*} [Field F] (q : F) (hq : eval q cert.d ≠ 0)
    (v : Fin 75 → F) (hv : (rawMatrix q).mulVec v=0) : v=0 := by
  have h := congrArg (fun a : Matrix (Fin 75) (Fin 75) F => a.mulVec v)
    (left_inverse_polynomial q)
  change (inverseNumer q * rawMatrix q).mulVec v =
    ((eval q cert.d) • (1 : Matrix (Fin 75) (Fin 75) F)).mulVec v at h
  rw [←Matrix.mulVec_mulVec,hv,Matrix.mulVec_zero,Matrix.smul_mulVec_assoc,Matrix.one_mulVec] at h
  funext i
  have hi := congrFun h.symm i
  exact (mul_eq_zero.mp hi).resolve_left hq

theorem isotropic_no_charge (q : ℝ) (hq : 1<q) (v : Fin 75 → ℝ)
    (hv : (rawMatrix q).mulVec v=0) : v=0 :=
  no_kernel q (strictly_positive q hq).ne' v hv

#print axioms full_certificate
#print axioms matches_lattice
#print axioms strictly_positive
#print axioms left_inverse_polynomial
#print axioms isotropic_no_charge
end ChargeScan144.Iso
