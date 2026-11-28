import Ports35Count
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace Joint36
open scoped BigOperators
open Matrix

-- The Fourier block with simultaneous reorientation of H sites.
def chi (m : Bool) : ℝ := if m then -1 else 1
def vertical (q : ℝ) (h d : ℕ) (m : Bool) := q^d + chi m*q^(h-d)
noncomputable def seam (q : ℝ) (d : ℕ) (m : Bool) := (q^d + chi m*q^(3-d))/2

theorem six_bit_mix (q : ℝ) (h : 0<q) (h' : q<1) (m : Bool) :
    vertical q 6 1 m ≠ 0 := by
  cases m
  · simp [vertical,chi]; positivity
  · have a:=Ports35Count.taller_feedback q h h' 3
    simp [vertical,chi] at *
    linarith

theorem signed_order (q : ℝ) (h : 0<q) (h' : q<1) (a b : ℕ) (ab : a<b) : q^b<q^a := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_lt ab
  have hp : q^(c+1)<1 := pow_lt_one h.le h' (Nat.succ_ne_zero _)
  rw [show a+c+1=a+(c+1) by omega,pow_add]
  simpa using mul_lt_mul_of_pos_left hp (pow_pos h a)

theorem three_seam (q : ℝ) (h : 0<q) (h' : q<1) (d : ℕ) (hd : d≤3) (m : Bool) :
    seam q d m ≠ 0 := by
  cases m
  · simp [seam,chi]; positivity
  · have hh : d<3-d ∨ 3-d<d := by omega
    cases hh with
    | inl hh => have hp:=signed_order q h h' _ _ hh; simp [seam,chi]; linarith
    | inr hh => have hp:=signed_order q h h' _ _ hh; simp [seam,chi]; linarith

-- Nearest-neighbour toggles are transitive on each even/odd marker class.
def parity : List Bool → Bool
 | [] => false
 | b::s => xor b (parity s)

theorem cancel_xor (a b c : Bool) (h : xor a b=xor a c) : b=c := by
  cases a <;> cases b <;> cases c <;> simp_all
theorem exchange_xor (x y a b c : Bool) (xy : x≠y) (h : xor x (xor a b)=xor y c) :
    xor (!a) b = c := by cases x <;> cases y <;> cases a <;> cases b <;> cases c <;> simp_all

theorem only_parity_aux {T : Type*} (f : List Bool → T)
    (mix : ∀ p s a b, f (p++a::b::s)=f (p++(!a)::(!b)::s)) :
    ∀ n p a b, a.length=n → b.length=n → parity a=parity b → f (p++a)=f (p++b) := by
  intro n
  induction n with
  | zero =>
    intro p a b ha hb _
    rw [List.length_eq_zero.mp ha,List.length_eq_zero.mp hb]
  | succ n ih =>
    intro p a b ha hb hp
    cases a with
    | nil => cases ha
    | cons x s =>
      cases b with
      | nil => cases hb
      | cons y t =>
        have ls : s.length=n := Nat.succ.inj ha
        have lt : t.length=n := Nat.succ.inj hb
        by_cases eq : x=y
        · subst y
          simpa using ih (p++[x]) s t ls lt (cancel_xor _ _ _ hp)
        · cases s with
          | nil =>
            have ht : t=[] := List.length_eq_zero.mp (lt.trans ls.symm)
            subst t
            cases x <;> cases y <;> simp_all only [parity,Bool.xor_false]
          | cons u us =>
            have hxy : (!x)=y := by cases x <;> cases y <;> first | rfl | exact (eq rfl).elim
            have par : parity ((!u)::us)=parity t := exchange_xor _ _ _ _ _ eq hp
            calc
              f (p++x::u::us)=f (p++(!x)::(!u)::us) := mix p us x u
              _=f (p++y::t) := by
                rw [hxy]
                simpa using ih (p++[y]) ((!u)::us) t ls lt par
-- General matrix theorem for arbitrary (not necessarily diagonal) block operators.
-- A strictly positive local transition, and commuting separating diagonal
-- fields produced by independently reorienting its boundary neighbours.
theorem diagonal_rigidity {ι : Type*} [Fintype ι] [DecidableEq ι]
  (O B : Matrix ι ι ℝ) (hp : ∀ i j, 0<B i j)
  (comm : O*B=B*O) (sep : ∀ i j, i≠j → ∃ d : ι→ℝ,
       d i ≠ d j ∧ O*diagonal d=diagonal d*O) :
  ∀ i j, if i=j then O i i=O j j else O i j=0 ∧ O i i=O j j := by
  have off : ∀ i j, i≠j → O i j=0 := by
    intro i j ne
    obtain ⟨d,hd,hdc⟩:=sep i j ne
    have vv:=congrFun (congrFun hdc i) j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at vv
    exact (mul_eq_zero.mp (show O i j * (d j-d i)=0 by linarith only [vv])).resolve_right (sub_ne_zero.mpr hd.symm)
  intro i j
  split_ifs with eq
  · rw [eq]
  · refine ⟨off i j eq, ?_⟩
    have h:=congrFun (congrFun comm i) j
    simp only [Matrix.mul_apply] at h
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j] at h
    · exact sub_eq_zero.mp ((mul_eq_zero.mp (show (O i i-O j j)*B i j=0 by linarith only [h])).resolve_right (ne_of_gt (hp i j)))
    · intro u _hu hne
      rw [off u j hne,mul_zero]
    · simp
    · intro u _hu hne
      rw [off i u hne.symm,zero_mul]
    · simp

-- Cancelling the common invertible longitudinal factor extracts a field ratio.
theorem ratio_commutes {R : Type*} [Monoid R] (O B D Binv : R) (inv : Binv*B=1)
  (hb : O*B=B*O) (hd : O*(B*D)=(B*D)*O) : O*D=D*O := by
  have h : B*(O*D)=B*(D*O) := by simpa only [mul_assoc] using
    (show (B*O)*D=(B*D)*O by rw [←hb,mul_assoc,hd])
  simpa [←mul_assoc,inv] using congrArg (Binv*·) h

-- Direct geometry: two adjacent three-site columns represented by six bits.
-- The common orientation complements all six, the fixed type has first bit 0.
def six (a : Nat) (u : Bool) := if u then 63-2*a else 2*a
def ham (h a b : Nat) := ((List.range h).filter (a ^^^ b).testBit).length
def raw_check := (List.range 32).all fun a => (List.range 32).all fun b =>
  [false,true].all fun u => [false,true].all fun v =>
    let d:=ham 6 (six a false) (six b false)
    let c:=ham 3 (six a false / 8) (six b false)
    (ham 6 (six a u) (six b v) == (if u=v then d else 6-d)) &&
    (ham 3 (six a u /8) (six b v) == (if u=v then c else 3-c))
theorem six_spin_geometry : raw_check=true := by native_decide

theorem fourier_V (q : ℝ) (h d : ℕ) (m u : Bool) :
    q^(if u=false then d else h-d)*(if m then chi false else 1) +
    q^(if u=true then d else h-d)*(if m then chi true else 1) =
    vertical q h d m * (if m then chi u else 1) := by
  cases m <;> cases u <;> simp [chi,vertical]; ring
theorem fourier_seam (q : ℝ) (d : ℕ) (u v : Bool) :
    q^(if u=v then d else 3-d) = seam q d false + seam q d true*chi u*chi v := by
  cases u <;> cases v <;> simp [seam,chi] <;> ring
theorem fields_separate (q : ℝ) (hq : 0<q) (hq' : q<1) : q ≠ q⁻¹ := by
  have h : q*q<1 := by nlinarith [mul_lt_mul_of_pos_left hq' hq]
  intro e
  have eq : q*q=1 := by nth_rw 2 [e]; exact mul_inv_cancel hq.ne'
  linarith
-- For a boundary pair only the outer column is independently controlled.
-- Once that column is fixed by the field ratios, its eight diagonal blocks
-- are equal: for one input column c all eight output columns b see the same
-- invertible inner factor A(c), up to a nonzero scalar.
theorem peel {R I : Type*} [Monoid R] (F A : I→R) (c : I) (rightInv : R)
    (inv : A c * rightInv=1)
    (comm : ∀ b k, F b*A k=A k*F k) :
    (∀ b, F b=F c) ∧ (∀ k, F c*A k=A k*F c) := by
  have eq : ∀ b, F b=F c := by
    intro b
    have v : F b*A c=F c*A c := (comm b c).trans (comm c c).symm
    simpa [mul_assoc,inv] using congrArg (·*rightInv) v
  exact ⟨eq, fun k => (comm c k).trans (congrArg (A k*·) (eq k))⟩
-- The same mechanism holds for every odd number of seam bonds, and for any
-- orientation-block containing at least three sites, independent of its width.
theorem odd_seam (q : ℝ) (h : 0<q) (h' : q<1) (r d : ℕ) (hd : d≤2*r+1) :
    q^d - q^(2*r+1-d) ≠ 0 := by
  have hh : d<2*r+1-d ∨ 2*r+1-d<d := by omega
  rcases hh with hh|hh
  · exact sub_ne_zero.mpr (ne_of_gt (signed_order q h h' _ _ hh))
  · exact sub_ne_zero.mpr (ne_of_lt (signed_order q h h' _ _ hh))
theorem any_block_mix (q : ℝ) (h : 0<q) (h' : q<1) (n : ℕ) :
    q-q^((3+n)-1)≠0 := by
  have e : 1<3+n-1 := by omega
  exact sub_ne_zero.mpr (by simpa using ne_of_gt (signed_order q h h' _ _ e))end Joint36







