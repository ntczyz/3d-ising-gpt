import Tail151

/-! Convex interpolation of diagonal costs on nested first returns.
    All costs are charged on physical arrival layers. -/
open Finset Mirror150 Tile148 Return150 Restart151 Fold151Rank Words151 Real
open Pauli149 (Mat plus compatible T)
open scoped Matrix BigOperators
noncomputable section
namespace Words152
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "X" => Config I
variable {K : Mat I} {u v l : List I} {n : ℕ} {f g F : Config I → ℝ}

def scale (K : Mat I) (f : X → ℝ) :=
  K * Matrix.diagonal (fun x => exp (f x))

def Cert (K : Mat I) (n : ℕ) (l : List I) (f : X → ℝ) :=
  ∃ v : X → ℝ, Major (process n (scale K f) l) (fun x => exp (v x))

theorem pos_scale (p : Positive K) (f : X → ℝ) : Positive (scale K f) := by
  intro x y
  rw [scale,Matrix.mul_diagonal]
  exact mul_nonneg (p x y) (exp_pos _).le

theorem physical_word (K : Mat I) (f : X → ℝ) (y x : X) (w : List X) :
    weight (scale K f) y x w = weight K y x w * exp (bill f w + f y) := by
  induction w generalizing x with
  | nil => simp [weight,scale,bill,Matrix.mul_diagonal]
  | cons z w ih =>
    rw [weight,weight,ih,bill,scale,Matrix.mul_diagonal]
    simp only [exp_add]
    ring

theorem physical_pos (pos : Positive K) (y x : X) (w : List X) :
    0 ≤ weight K y x w := by
  induction w generalizing x with
  | nil => exact pos _ _
  | cons z _ ih => exact mul_nonneg (pos _ _) (ih _)

def row (K : Mat I) (n : ℕ) (l : List I) (f v : X → ℝ) (x : X) :=
  ∑ y, ∑ w ∈ Words151.run n atom l x y, weight K y x w *
    exp (bill f w+f y+v y-v x)

theorem as_words (K : Mat I) (n : ℕ) (l : List I) :
    process n K l = Words151.eval K (Words151.run n atom l) := by
  rw [eval_run valid_atom,eval_atom]

theorem as_rows (K : Mat I) (n : ℕ) (l : List I) (f v : X → ℝ) :
    Major (process n (scale K f) l) (fun x => exp (v x)) ↔
    ∀ x, row K n l f v x ≤ 1 := by
  have e (x : X) : row K n l f v x * exp (v x) =
      (process n (scale K f) l *ᵥ (fun i => exp (v i))) x := by
    rw [as_words]
    simp only [Matrix.mulVec,Matrix.dotProduct,Words151.eval,row,sum_mul]
    refine sum_congr rfl (fun y _ => sum_congr rfl ?_)
    intro w _
    rw [physical_word,mul_assoc,exp_sub,div_mul_cancel₀ _ (exp_pos _).ne',exp_add]
    ring
  unfold Major
  apply forall_congr'
  intro x
  rw [←e,←le_div_iff (exp_pos _),div_self (exp_pos _).ne']

-- The arithmetic-geometric inequality for a single path. We only
-- need exp's tangent at zero, not any theorem about spectral radii.
theorem convex_exp (s : ℝ) (hs : 0 ≤ s) (ks : s≤1) (x y : ℝ) :
    exp (s*x+(1-s)*y) ≤ s*exp x+(1-s)*exp y := by
  let u := s*x+(1-s)*y
  have p (z : ℝ) : (z-u+1) * exp u ≤ exp z := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (z-u)) (exp_pos u).le
    rwa [exp_sub,div_mul_cancel₀ _ (exp_pos u).ne'] at h
  calc
    _ = s*((x-u+1)*exp u) + (1-s)*((y-u+1)*exp u) := by dsimp [u]; ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (p x) hs)
       (mul_le_mul_of_nonneg_left (p y) (sub_nonneg.mpr ks))

theorem convex (pos : Positive K) (p : Cert K n l f) (q : Cert K n l g)
    {s : ℝ} (hs : 0 ≤ s) (ks : s≤1)
    (dom : ∀ x, F x ≤ s*f x+(1-s)*g x) : Cert K n l F := by
  obtain ⟨v,p⟩ := p
  obtain ⟨w,q⟩ := q
  let u := fun x => s*v x+(1-s)*w x
  refine ⟨u,(as_rows ..).mpr ?_⟩
  intro x
  have bill_le (a : List X) : bill F a ≤ s*bill f a + (1-s)*bill g a := by
    induction a with
    | nil => simp [bill]
    | cons y a ih =>
      simp only [bill]
      linarith only [ih,dom y]
  have hp := (as_rows ..).mp p x
  have hq := (as_rows ..).mp q x
  calc
    _ ≤ s*row K n l f v x + (1-s)*row K n l g w x := by
      simp only [row,mul_sum,←sum_add_distrib]
      apply sum_le_sum
      intro y _
      apply sum_le_sum
      intro a _
      rw [mul_left_comm s,mul_left_comm (1-s),←mul_add]
      apply mul_le_mul_of_nonneg_left _ (physical_pos pos y x a)
      refine le_trans ?_ (convex_exp s hs ks _ _)
      apply exp_le_exp.mpr
      dsimp only [u]
      linarith only [dom y,bill_le a]
    _ ≤ s*1+(1-s)*1 := add_le_add (mul_le_mul_of_nonneg_left hp hs)
      (mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr ks))
    _ = 1 := by ring

theorem cert_of_major {h : Config I → ℝ}
    (live : ∀ x, active l x=true → 0<h x)
    (safe : Major (process n (scale K f) l) h) : Cert K n l f := by
  let v := fun x => if 0<h x then log (h x) else 0
  have supp := supported_process n (K:=scale K f) (s:=fun _ => true)
    (by intro _ _ e; contradiction) l
  refine ⟨v,?_⟩
  intro i
  have e : (process n (scale K f) l *ᵥ (fun x => exp (v x))) i =
      (process n (scale K f) l *ᵥ h) i := by
    apply sum_congr rfl
    intro j _
    cases g : active l j with
    | true => simp only [v,if_pos (live j g),exp_log (live j g)]
    | false => simp only [supp i j g,zero_mul]
  rw [e]
  refine (safe i).trans ?_
  by_cases pos : 0<h i
  · simp [v,pos,exp_log pos]
  · exact (le_of_not_gt pos).trans (exp_pos _).le

theorem strictly_live {u : List I} {h : Config I → ℝ} {α : ℝ}
    (good : Restricted K (active u)) (nn : ∀ x, 0≤h x) (hp : 0<h plus)
    (eig : K *ᵥ h=α • h) (x : X) (hx : active u x=true) (ap : 0<α) : 0<h x := by
  have e : 0 < (K *ᵥ h) x :=
    (mul_pos (good.strict x plus hx (retained u)) hp).trans_le
      (single_le_sum (f:=fun y => K x y*h y)
        (fun y _ => mul_nonneg (good.nn _ _) (nn _)) (mem_univ plus))
  rw [eig,Pi.smul_apply,smul_eq_mul] at e
  exact pos_of_mul_pos_right e ap.le

def cost (u v : List I) (a L : ℝ) (x : X) :=
  log a * suffix u v x - log (2*a*L) * hit u x

theorem scale_cost (K : Mat I) (u v : List I) {a L : ℝ} (ha : 1<a) (hL : 1≤L) :
    scale K (cost u v a L) = K * Matrix.diagonal (tilt u v a (2*a*L)) := by
  have e (x : X) : exp (cost u v a L x) = tilt u v a (2*a*L) x := by
    have az := zero_lt_one.trans ha
    have p : 0<2*a*L := by positivity
    cases h : active u x
    · simp [cost,hit,suffix,h,tilt]
    · simp only [cost,suffix,h,ite_true,hit,mul_one,tilt,exp_sub,exp_log p,
        mul_comm (log a),Real.exp_nat_mul,Real.exp_log az]
      rw [div_eq_mul_inv,mul_comm]
  rw [scale,show (fun x => exp (cost u v a L x))=tilt u v a (2*a*L) from funext e]

theorem cert_prefix {c α a L : ℝ} {h : Config I → ℝ}
    (good : Restricted (process n K u) (active u))
    (k : Kernel (process n K u) v h α c)
    (ha : 1<a) (step : 2*(a-1)*c^2 ≤ 1) (hL : 1≤L) (lo : α≤L) :
    Cert K n (u++v) (cost u v a L) := by
  have az := zero_lt_one.trans ha
  have p : 0<2*a*L := by positivity
  have live (x : X) (hx : active (u++v) x=true) : 0<h x := by
    have ok := (passed_iff ..).mp hx
    refine strictly_live good k.h0 k.hp k.eig x ?_ k.ap
    exact (passed_iff ..).mpr ⟨rfl,fun i hi => ok.2 i (List.mem_append.mpr (Or.inl hi))⟩
  refine cert_of_major live ?_
  rw [scale_cost K u v ha hL,transport]
  let A := boost v (process n K u) a
  have nn : Positive ((2*a*L)⁻¹ • A) := by
    intro x y
    exact mul_nonneg (inv_nonneg.mpr p.le) (mul_nonneg (k.pos _ _) (pow_nonneg az.le _))
  refine pass_major _ nn k.h0 ?_ v
  intro x
  change ∑ y, ((2*a*L)⁻¹ • A) x y * h y ≤ h x
  simp only [Matrix.smul_apply,smul_eq_mul,mul_assoc,←mul_sum]
  rw [←mul_assoc 2 a L,inv_mul_le_iff p]
  exact (general_row k ha.le step x).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lo (by positivity)) (k.h0 _))

def ratio (a L : ℝ) := 1-1/budget a L
def error (a L : ℝ) (j : ℕ) := log (2*a*L) * (ratio a L)^j
def target (u v : List I) (a L : ℝ) (x : X) :=
  log a * suffix u v x - error a L u.length

theorem mix {a L : ℝ} (ha : 1<a) (hL : 1≤L) :
    (1-ratio a L)*log (2*a*L) = log a := by
  have p := log_pos ha
  have b := zero_lt_one.trans_le (budget_one ha hL)
  have e : log (2*a*L)=budget a L*log a := (div_mul_cancel₀ _ p.ne').symm
  rw [ratio,sub_sub_cancel,e,←mul_assoc,one_div,inv_mul_cancel b.ne',one_mul]

theorem iteration {a L : ℝ} (ha : 1<a) (hL : 1≤L) (pos : Positive K)
    (local_cert : ∀ u v, u++v=l → Cert K n l (cost u v a L))
    (u v : List I) (e : u++v=l) :
    Cert K n l (target u v a L) := by
  induction u using List.reverseRecOn generalizing v with
  | nil =>
    have eq : target [] v a L=cost [] v a L := by
      funext x
      simp [target,cost,error,hit,active,passed]
    rw [eq]
    exact local_cert _ _ e
  | append_singleton u i ih =>
    have ep : u++(i::v)=l := by simpa only [List.append_assoc,List.singleton_append] using e
    have s := ratio_spec (budget_one ha hL)
    refine convex pos (ih _ ep) (local_cert u (i::v) ep)
      (s:=(ratio a L)) s.1 s.2.le (fun x => le_of_eq ?_)
    simp only [target,cost,error,List.length_append,List.length_singleton,pow_succ,
      prefix_split]
    linear_combination (hit u x) * mix ha hL

theorem reduced {a L : ℝ} (ha : 1<a) (hL : 1≤L) (pos : Positive K)
    (local_cert : ∀ u v, u++v=l → Cert K n l (cost u v a L)) :
    Cert K n l (fun _ => -error a L l.length) := by
  have h := iteration ha hL pos local_cert l [] (List.append_nil _)
  refine convex pos h h (s:=1) zero_le_one le_rfl ?_
  intro x
  simp only [one_mul,sub_self,zero_mul,add_zero,target]
  have hx : 0≤suffix l [] x := by unfold suffix; split <;> positivity
  linarith [mul_nonneg (log_pos ha).le hx]

variable {t q z : ℝ} {E : Finset (I × I)}
theorem partial_cert (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (D : ℕ) (hd : ∀ i, degree E i ≤ D) (u v w : List I)
    (nd : ((u++v)++w).Nodup) (all : ∀ i, i∈(u++v)++w)
    (n : ℕ) (root : IsRoot (T t q E) ((u++v)++w) (n+2) z) :
    let a := factor q D
    let L := loss (q^(D+2)) (n+1)
    Cert (z • T t q E) (n+2) (u++v) (cost u v a L) := by
  rw [List.append_assoc] at nd all root
  obtain ⟨α,h,ap,h0,hp,eig,lo,st,_⟩ := prefix_upper ht lt hq hc E D hd u (v++w) nd all n root
  let A := process (n+2) (z • T t q E) u
  have good := still_valid t q z ht lt hq root.1 E u (Nat.succ_pos (n+1))
  have k : Kernel A v h α (q^(D+2)) :=
    ⟨good.nn,h0,hp,eig,ap,nd.of_append_right.of_append_left,
      fun i hi => st i (List.mem_append.mpr (Or.inl hi))⟩
  obtain ⟨ha,hs⟩ := factor_spec q D (zero_lt_one.trans_le hq)
  exact cert_prefix good k ha hs
    ((loss_spec (q^(D+2)) n).elim le_of_lt (fun r => r.1.le)) lo

theorem decrease (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (D : ℕ) (hd : ∀ i, degree E i ≤ D) (l w : List I)
    (nd : (l++w).Nodup) (all : ∀ i, i∈l++w)
    (n : ℕ) (root : IsRoot (T t q E) (l++w) (n+2) z) :
    let a := factor q D
    let L := loss (q^(D+2)) (n+1)
    let y := z/exp (error a L l.length)
    ∃ r, (∀ x, 0<r x) ∧ Major (process (n+2) (y • T t q E) l) r := by
  let a := factor q D
  let L := loss (q^(D+2)) (n+1)
  have p : Positive (z • T t q E) :=
    fun i j => (mul_pos root.1 (entry_pos t q ht lt hq E i j)).le
  have lp : 1≤L := (loss_spec _ _).elim le_of_lt (fun r => r.1.le)
  have ap : 1<a := (factor_spec q D (zero_lt_one.trans_le hq)).1
  have each (u v : List I) (e : u++v=l) :
      Cert (z • T t q E) (n+2) l (cost u v a L) := by
    subst l
    exact partial_cert ht lt hq hc D hd u v w nd all n root
  obtain ⟨r,h⟩ := reduced ap lp p each
  have eq : scale (z • T t q E) (fun _ => -error a L l.length) =
      (z / exp (error a L l.length)) • T t q E := by
    ext i j
    rw [scale,Matrix.mul_diagonal,exp_neg]
    simp only [Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv]
    ring
  rw [eq] at h
  exact ⟨fun i => exp (r i),fun _ => exp_pos _,h⟩

theorem ordered {A B : Mat I} (b : Below A B) (l : List I) (n : ℕ) :
    Below (process n A l) (process n B l) := by
  induction l generalizing A B with
  | nil => exact b
  | cons i _ ih => exact ih (cmp_mul (self (positive_gate (pin i))) (cmp_visit b _ _))

theorem exclude {A B : Mat I} (b : Below A B) (sym : Aᵀ=A)
    (strict : A plus plus < B plus plus) {h r : Config I → ℝ}
    (nn : ∀ i, 0≤h i) (hp : 0<h plus) (eig : A *ᵥ h=h)
    (rp : ∀ i, 0<r i) (up : Major B r) : False := by
  have eq : ∑ i, h i*(A *ᵥ r) i = ∑ i, h i*r i := by
    have sy (i j : X) : A i j=A j i := congrArg (fun M : Mat I => M j i) sym
    calc
      _ = ∑ i, (A *ᵥ h) i * r i := by
        simp only [Matrix.mulVec,Matrix.dotProduct,mul_sum,sum_mul]
        rw [sum_comm]
        refine sum_congr rfl (fun i _ => sum_congr rfl ?_)
        intro j _
        rw [sy i j]
        ring
      _ = _ := by rw [eig]
  have bad : (∑ i, h i*(A *ᵥ r) i) < ∑ i, h i*r i := by
    apply sum_lt_sum
    · intro i _
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (up i)) (nn _)
      exact sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (b.le _ _) (rp j).le)
    · refine ⟨plus,mem_univ _,mul_lt_mul_of_pos_left (lt_of_lt_of_le ?_ (up plus)) hp⟩
      exact sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right (b.le _ _) (rp i).le)
        ⟨plus,mem_univ _,mul_lt_mul_of_pos_right strict (rp _)⟩
  exact bad.ne eq

theorem compare_root (ht : 0<t) (lt : t<1) (hq : 1≤q)
    (E : Finset (I × I)) (n : ℕ) (l : List I) {w y : ℝ}
    (hw : 0<w) {h r : Config I → ℝ} (nn : ∀ i, 0≤h i) (hp : 0<h plus)
    (eig : process (n+1) (w • T t q E) l *ᵥ h = h)
    (rp : ∀ i, 0<r i) (up : Major (process (n+1) (y • T t q E) l) r) :
    y≤w := by
  by_contra! bad
  have small := still_valid t q w ht lt hq hw E l (Nat.succ_pos n)
  have b : Below (w • T t q E) (y • T t q E) :=
    ⟨fun i j => (mul_pos hw (entry_pos t q ht lt hq E i j)).le,
     fun i j => mul_le_mul_of_nonneg_right bad.le (entry_pos t q ht lt hq E i j).le⟩
  exact exclude (ordered b l (n+1)) small.symm
    (strict_test _ (entry_pos t q ht lt hq E) n l hw.le bad) nn hp eig rp up

theorem lower_ratio (ht : 0<t) (lt : t<1) (hq : 1≤q)
    (E : Finset (I × I)) (n : ℕ) (l v : List I)
    (all : ∀ i, i∈l++v) (root : IsRoot (T t q E) (l++v) (n+1) z)
    {w : ℝ} (hw : 0<w) {h : Config I → ℝ} (nn : ∀ i, 0≤h i) (hp : 0<h plus)
    (eig : process (n+1) (w • T t q E) l *ᵥ h=h) : w ≤ z := by
  have valid := still_valid t q w ht lt hq hw E l (Nat.succ_pos n)
  have g := pass_major (n+1) valid.nn nn (fun i => (congrFun eig i).le) v plus
  rw [←process_append,scalar_read _ _ _ all] at g
  by_contra! bad
  have high := strict_test _ (entry_pos t q ht lt hq E) n (l++v) root.1.le bad
  rw [root.2] at high
  exact (lt_mul_of_one_lt_left hp high).not_le g

theorem ratio_bound (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (D : ℕ) (hd : ∀ i, degree E i ≤ D) (l v : List I)
    (nd : (l++v).Nodup) (all : ∀ i, i∈l++v)
    (n : ℕ) (root : IsRoot (T t q E) (l++v) (n+2) z)
    {w : ℝ} (hw : 0<w) {h : Config I → ℝ} (nn : ∀ i, 0≤h i) (hp : 0<h plus)
    (eig : process (n+2) (w • T t q E) l *ᵥ h=h) :
    let a := factor q D
    let L := loss (q^(D+2)) (n+1)
    1 ≤ z/w ∧ z/w ≤ exp (error a L l.length) := by
  obtain ⟨r,rp,up⟩ := decrease ht lt hq hc D hd l v nd all n root
  have lb := lower_ratio ht lt hq E (n+1) l v all root hw nn hp eig
  have ub := compare_root ht lt hq E (n+1) l hw nn hp eig rp up
  refine ⟨(one_le_div hw).mpr lb,(div_le_iff hw).mpr ?_⟩
  rw [mul_comm]
  exact (div_le_iff (exp_pos _)).mp ub

theorem ratio_range {a L : ℝ} (ha : 1<a) (hL : 1≤L) :
    0 < log (2*a*L) ∧ 0 < ratio a L ∧ ratio a L < 1 := by
  have az := zero_lt_one.trans ha
  have al : a<2*a*L := by nlinarith
  have p := log_pos (ha.trans al)
  have hi : 1<budget a L := by
    rw [budget,one_lt_div (log_pos ha)]
    exact log_lt_log az al
  exact ⟨p,sub_pos.mpr ((div_lt_one (zero_lt_one.trans hi)).mpr hi),
    (ratio_spec hi.le).2⟩

-- The positive end-of-word factor a survives the interpolation.
theorem final_cost (K : Mat I) (n : ℕ) (l : List I) {a : ℝ} (ap : 0<a) (L : ℝ) :
    process n (scale K (target l [] a L)) l =
    a • process n (exp (-error a L l.length) • K) l := by
  let d := fun x => exp (log a * hit l x)
  have eq : scale K (target l [] a L) =
      (exp (-error a L l.length) • K) * Matrix.diagonal d := by
    ext i j
    have e : suffix l [] j = hit l j := by simp [hit,suffix,rank]
    simp only [scale,Matrix.mul_diagonal,Matrix.smul_apply,smul_eq_mul,d,target,e,
      sub_eq_add_neg,exp_add]
    ring
  have keep (i : I) (hi : i∈l) (x : X) (hx : pin i x=false) : d x=1 := by
    have no : active l x≠true := by
      intro h
      have b := ((passed_iff ..).mp h).2 i hi
      simp [pin,b] at hx
    simp [d,hit,no]
  let V := exp (-error a L l.length) • K
  have supp := supported_process (K:=V) (s:=fun _ => true) n
    (by intro _ _ e; contradiction) l
  rw [eq,transmit _ _ _ keep]
  ext i j
  rw [Matrix.mul_diagonal,Matrix.smul_apply,smul_eq_mul]
  cases h : active l j with
  | true => simp [d,hit,h,exp_log ap,mul_comm]
  | false => simp only [supp i j h,zero_mul,mul_zero]

theorem uniform_gap (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (D : ℕ) (hd : ∀ i, degree E i ≤ D) (l w : List I)
    (nd : (l++w).Nodup) (all : ∀ i, i∈l++w)
    (n : ℕ) (root : IsRoot (T t q E) (l++w) (n+2) z) :
    let a := factor q D
    let L := loss (q^(D+2)) (n+1)
    let y := z/exp (error a L l.length)
    ∃ r : Config I → ℝ, (∀ x, 0<r x) ∧
      ∀ x, (process (n+2) (y • T t q E) l *ᵥ r) x ≤ (a:ℝ)⁻¹*r x := by
  let a := factor q D
  let L := loss (q^(D+2)) (n+1)
  have p : Positive (z • T t q E) :=
    fun i j => (mul_pos root.1 (entry_pos t q ht lt hq E i j)).le
  have lp : 1≤L := (loss_spec _ _).elim le_of_lt (fun r => r.1.le)
  have ap : 1<a := (factor_spec q D (zero_lt_one.trans_le hq)).1
  have each (u v : List I) (e : u++v=l) :
      Cert (z • T t q E) (n+2) l (cost u v a L) := by
    subst l
    exact partial_cert ht lt hq hc D hd u v w nd all n root
  obtain ⟨v,comp⟩ := iteration ap lp p each l [] (List.append_nil _)
  have az := zero_lt_one.trans ap
  rw [final_cost _ _ _ az,smul_smul,exp_neg,mul_comm _ z,←div_eq_mul_inv] at comp
  refine ⟨fun i => exp (v i),fun _ => exp_pos _,?_⟩
  intro x
  have h := comp x
  simp only [Matrix.mulVec,Matrix.dotProduct,Matrix.smul_apply,smul_eq_mul,
    mul_assoc,←mul_sum] at h
  rw [inv_mul_eq_div,le_div_iff az,mul_comm]
  exact h

#print axioms as_rows
#print axioms convex_exp
#print axioms convex
#print axioms cert_of_major
#print axioms strictly_live
#print axioms cert_prefix
#print axioms mix
#print axioms iteration
#print axioms reduced
#print axioms partial_cert
#print axioms decrease
#print axioms ordered
#print axioms exclude
#print axioms compare_root
#print axioms lower_ratio
#print axioms ratio_bound
#print axioms ratio_range
#print axioms final_cost
#print axioms uniform_gap
end Words152
