import Words152
import Strict152

/-! An independent one-step contraction. Uses the mass of the R
    consecutive misses discarded by the next cut. -/
open Finset Mirror150 Tile148 Return150 Restart151 PrefixRoot152 Real
open Pauli149 (Mat plus compatible T)
open scoped Matrix BigOperators
noncomputable section
namespace Words152
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {K : Mat I} {l w : List I} {n : ℕ} {t q x y z c : ℝ} {E : Finset (I × I)}

def end_cost (l : List I) (z d : ℝ) (u : Config I) :=
  log z - log d * hit l u

theorem end_scaled (K : Mat I) (n : ℕ) (l : List I) {z d : ℝ}
    (hz : 0<z) (hd : 0<d) :
    process n (scale K (end_cost l z d)) l =
      d⁻¹ • process n (z • K) l := by
  let f := fun u => exp (-(log d * hit l u))
  have e : scale K (end_cost l z d) = (z • K) * Matrix.diagonal f := by
    ext i j
    simp only [scale,Matrix.mul_diagonal,Matrix.smul_apply,smul_eq_mul,f,end_cost,
      sub_eq_add_neg,exp_add,exp_log hz]
    ring
  have keep (i : I) (hi : i∈l) (u : Config I) (hu : pin i u=false) : f u=1 := by
    have no : active l u≠true := by
      intro h
      have b := ((passed_iff ..).mp h).2 i hi
      simp [pin,b] at hu
    simp [f,hit,no]
  have supp := supported_process (K:=z • K) (s:=fun _ => true) n
    (by intro _ _ e; contradiction) l
  rw [e,transmit _ _ _ keep]
  ext i j
  rw [Matrix.mul_diagonal,Matrix.smul_apply,smul_eq_mul]
  cases h : active l j with
  | true => simp [f,hit,h,exp_neg,exp_log hd,mul_comm]
  | false => simp only [supp i j h,zero_mul,mul_zero]

theorem end_cert {z d : ℝ} (hz : 0<z) (hd : 0<d) {h : Config I → ℝ}
    (live : ∀ i, active l i=true → 0<h i)
    (bound : ∀ i, (process n (z • K) l *ᵥ h) i ≤ d*h i) :
    Cert K n l (end_cost l z d) := by
  refine cert_of_major live ?_
  rw [end_scaled K n l hz hd]
  intro i
  simp only [Matrix.mulVec,Matrix.dotProduct,Matrix.smul_apply,smul_eq_mul,
    mul_assoc,←mul_sum]
  exact (inv_mul_le_iff hd).mpr (bound i)

def tau (c : ℝ) (n : ℕ) :=
  log (loss c (n+1))/(log (loss c (n+1))+price c (n+2))

theorem tau_spec (hc : 0<c) (n : ℕ) :
    0 ≤ tau c n ∧ tau c n < 1 ∧
    (1-tau c n) * log (loss c (n+1)) + tau c n * log (1-(Stable.chance c)^(n+2))=0 := by
  have t : 1≤loss c (n+1) := (loss_spec _ _).elim le_of_lt (fun r => r.1.le)
  have l := log_nonneg t
  have p := price_pos hc (n+1)
  have d := add_pos_of_nonneg_of_pos l p
  have eq : tau c n * (log (loss c (n+1))+price c (n+2)) = log (loss c (n+1)) :=
    div_mul_cancel₀ _ d.ne'
  refine ⟨div_nonneg l d.le,(div_lt_one d).mpr (lt_add_of_pos_right _ p),?_⟩
  unfold price at eq
  linarith

theorem next_step (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (D : ℕ) (hd : ∀ i, degree E i ≤ D) (l : List I) (i : I) (w : List I)
    (nd : ((l++[i])++w).Nodup) (all : ∀ j, j∈(l++[i])++w)
    (n : ℕ) (root : IsRoot (T t q E) ((l++[i])++w) (n+2) z)
    (early : Root (n+2) l (T t q E) x)
    (late : Root (n+2) (l++[i]) (T t q E) y) :
    log z - log y ≤ tau (q^(D+2)) n * (log z-log x) := by
  let c := q^(D+2)
  let L := loss c (n+1)
  let s := tau c n
  let M := T t q E
  have qp := zero_lt_one.trans_le hq
  have cp : 0<c := pow_pos qp _
  have lp : 1≤L := (loss_spec _ _).elim le_of_lt (fun r => r.1.le)
  have np : Positive M := fun a b => (entry_pos t q ht lt hq E a b).le
  have fresh : i ∉ l := fun h =>
    List.disjoint_left.mp (List.nodup_append.mp nd.of_append_left).2.2 h (by simp)
  have a : Cert M (n+2) (l++[i]) (end_cost (l++[i]) z L) := by
    obtain ⟨α,v,ap,nv,vp,eq,bnd,_⟩ :=
      prefix_upper ht lt hq hc E D hd (l++[i]) w nd all n root
    have good := still_valid t q z ht lt hq root.1 E (l++[i]) (Nat.succ_pos (n+1))
    refine end_cert root.1 (zero_lt_one.trans_le lp) (h:=v)
      (fun j h => strictly_live good nv vp eq j h ap) ?_
    intro j
    exact (congrFun eq j).le.trans (mul_le_mul_of_nonneg_right bnd (nv j))
  have b : Cert M (n+2) (l++[i]) (end_cost (l++[i]) x (1-Stable.chance c^(n+2))) := by
    obtain ⟨xp,v,nv,vp,eq⟩ := early
    have good := still_valid t q x ht lt hq xp E l (Nat.succ_pos (n+1))
    have eq' : process (n+2) (x • T t q E) l *ᵥ v=(1:ℝ) • v := by simpa using eq
    refine end_cert xp (retention cp (n+1)).1 (h:=v) ?_
      (local_loss ht lt hq hc D hd l i fresh xp v nv eq)
    intro j h
    refine strictly_live good nv vp eq' j ?_ zero_lt_one
    exact (passed_iff ..).mpr ⟨rfl,fun a ha =>
      ((passed_iff ..).mp h).2 _ (List.mem_append.mpr (Or.inl ha))⟩
  obtain ⟨s0,s1,mix0⟩ := tau_spec cp n
  let r := s*log x+(1-s)*log z
  have conv : Cert M (n+2) (l++[i]) (fun _ => r) := by
    refine convex np b a s0 s1.le (fun j => le_of_eq ?_)
    dsimp only [end_cost,r,s,L]
    linear_combination (hit (l++[i]) j)*mix0
  obtain ⟨v,h⟩ := conv
  have eq : scale M (fun _ => r) = exp r • M := by
    ext i j
    simp [scale,Matrix.mul_diagonal,mul_comm]
  rw [eq] at h
  have ub := PrefixRoot152.compare ht lt hq late (fun i => (exp_pos (v i)).le) (exp_pos _) h
  have d := log_le_log (exp_pos _) ub
  rw [log_exp] at d
  change _ ≤ s * _
  dsimp only [r] at d
  linarith

theorem tau_bound (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (D : ℕ) (hd : ∀ i, degree E i ≤ D) (l w : List I)
    (nd : (l++w).Nodup) (all : ∀ j, j∈l++w)
    (n : ℕ) (root : IsRoot (T t q E) (l++w) (n+2) z)
    (early : Root (n+2) l (T t q E) x) :
    log (z/x) ≤ (tau (q^(D+2)) n)^l.length * log (loss (q^(D+2)) (n+1)) := by
  rw [log_div root.1.ne' early.1.ne']
  induction l using List.reverseRecOn generalizing x w with
  | nil =>
    have qp := zero_lt_one.trans_le hq
    obtain ⟨α,h,eig⟩ := IsingPair150.exists_pair t q ht lt qp E
    have hx := PrefixRoot152.unique ht lt hq early (PrefixRoot152.empty eig)
    obtain ⟨w',hw,_,_,b⟩ := certified eig ht lt hq hc D hd n ([]++w) all nd
    have eq := unique_root _ (entry_pos t q ht lt hq E) (n+1) ([]++w)
      hw.1 root.1 hw.2 root.2
    rw [eq] at b
    have g := log_le_log (mul_pos eig.root root.1) b
    rw [log_mul eig.root.ne' root.1.ne'] at g
    rw [hx,log_inv,List.length_nil,pow_zero,one_mul]
    linarith
  | append_singleton u i ih =>
    obtain ⟨y,py⟩ := exists_root ht lt hq E u (n+1)
    have p := next_step ht lt hq hc D hd u i w nd all n root py early
    rw [List.append_assoc,List.singleton_append] at nd all root
    have tail := ih (i::w) nd all root py
    have nn := (tau_spec (pow_pos (zero_lt_one.trans_le hq) (D+2)) n).1
    rw [List.length_append,List.length_singleton,pow_succ']
    exact p.trans ((mul_le_mul_of_nonneg_left tail nn).trans_eq (mul_assoc _ _ _).symm)

#print axioms end_scaled
#print axioms end_cert
#print axioms tau_spec
#print axioms next_step
#print axioms tau_bound
end Words152
