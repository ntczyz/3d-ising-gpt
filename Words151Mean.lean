import Words151

/-! Length-weighted averages for independent circular words. -/
open Finset
open scoped BigOperators
noncomputable section
namespace Words151Mean
variable {A : Type*} [Fintype A]
variable {b k : ℕ}

def mass (p : A → ℝ) (x : Fin k → A) := ∏ i, p (x i)
def avg (p : A → ℝ) (f : (Fin k → A) → ℝ) :=
  ∑ x : Fin k → A, mass p x * f x

theorem normalized (p : A → ℝ) (hp : ∑ a, p a = 1) (k : ℕ) :
    ∑ x : Fin k → A, mass p x = 1 := by
  have h := prod_univ_sum (fun _ : Fin k => (univ : Finset A)) (fun _ => p)
  rw [Fintype.piFinset_univ] at h
  simp only [hp,prod_const_one] at h
  exact h.symm

def cat (b k : ℕ) : ((Fin b → A) × (Fin k → A)) ≃ (Fin (b+k) → A) where
  toFun u := Fin.append u.1 u.2
  invFun x := (fun i => x (Fin.castAdd k i),fun i => x (Fin.natAdd b i))
  left_inv u := by ext <;> simp
  right_inv x := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp
    · intro j
      simp

theorem marginal (p : A → ℝ) (hp : ∑ a, p a = 1) (h : b≤k)
    (f : (Fin b → A) → ℝ) :
    avg p (fun x : Fin k → A => f (fun i => x (Fin.castLE h i))) = avg p f := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold avg
  rw [←(cat (A:=A) b c).sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  have fact (y : Fin c → A) :
      mass p (cat b c (x,y)) = mass p x * mass p y := by
    unfold mass
    rw [Fin.prod_univ_add]
    simp [cat]
  have head (y : Fin c → A) : (fun i => cat b c (x,y) (Fin.castLE h i))=x := by
    funext i
    exact Fin.append_left x y i
  simp only [fact,head,←sum_mul,←mul_sum,normalized p hp,mul_one]

theorem exchangeable (p : A → ℝ) (e : Equiv.Perm (Fin k))
    (f : (Fin k → A) → ℝ) :
    avg p (fun x => f (fun i => x (e i))) = avg p f := by
  unfold avg
  refine Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl A)) _ _ ?_
  intro x
  change mass p x * _ = mass p (fun i => x (e i)) * f (fun i => x (e i))
  rw [show mass p (fun i => x (e i))=mass p x from Equiv.prod_comp e (fun i => p (x i))]

section Circular
variable [NeZero k]
def rotate (a : Fin k) (x : Fin k → A) : Fin k → A := fun i => x (a+i)

theorem one_start (p : A → ℝ) (hp : ∑ a, p a = 1) (h : b≤k)
    (f : (Fin b → A) → ℝ) (a : Fin k) :
    avg p (fun x => f (fun i => x (a + Fin.castLE h i))) = avg p f := by
  exact (exchangeable p (Equiv.addLeft a)
    (fun x : Fin k → A => f (fun i => x (Fin.castLE h i)))).trans (marginal p hp h f)

theorem all_starts (p : A → ℝ) (hp : ∑ a, p a = 1) (h : b≤k)
    (f : (Fin b → A) → ℝ) :
    avg p (fun x : Fin k → A => ∑ a, f (fun i => x (a + Fin.castLE h i))) =
      k * avg p f := by
  unfold avg
  simp only [mul_sum]
  rw [sum_comm]
  change (∑ a : Fin k, avg p (fun x => f (fun i => x (a + Fin.castLE h i)))) = _
  simp only [one_start p hp h f,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [avg,mul_sum]
end Circular

section Layers
variable {J : Type*} (u : A → List J)

-- A letter produces its departure layers, including its origin but
-- excluding its last vertex. The next letter starts at that vertex.
def layers (x : Fin k → A) := (List.ofFn (fun i => u (x i))).join

theorem layers_min (pos : ∀ a, 1 ≤ (u a).length) (x : Fin k → A) :
    k ≤ (layers u x).length := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [layers,List.ofFn_succ,List.join_cons,List.length_append]
    have h := ih (fun i => x i.succ)
    simp only [layers] at h
    have a := pos (x 0)
    omega

theorem layer_prefix (h : b≤k) (x : Fin k → A) :
    ∃ t, layers u x = layers u (fun i => x (Fin.castLE h i)) ++ t := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨layers u (fun i : Fin c => x (Fin.natAdd b i)),?_⟩
  unfold layers
  rw [List.ofFn_add,List.join_append]
  rfl

theorem enough (pos : ∀ a, 1 ≤ (u a).length) (x : Fin (k+1) → A)
    (t : ℕ) (ht : t < (u (x 0)).length) :
    k+1 ≤ ((layers u x).drop t).length := by
  rw [List.length_drop,layers,List.ofFn_succ,List.join_cons,List.length_append]
  have h := layers_min u pos (fun i : Fin k => x i.succ)
  simp only [layers] at h
  omega

def scan (b : ℕ) (f : List J → ℝ) (x : Fin (k+1) → A) :=
  ∑ t ∈ range (u (x 0)).length, f (((layers u x).drop t).take b)

theorem scan_prefix (pos : ∀ a, 1 ≤ (u a).length) (h : b+1≤k+1)
    (f : List J → ℝ) (x : Fin (k+1) → A) :
    scan u (b+1) f x =
    scan u (b+1) f (fun i => x (Fin.castLE h i)) := by
  obtain ⟨tail,he⟩ := layer_prefix u h x
  unfold scan
  simp only [Fin.castLE_zero]
  refine sum_congr rfl ?_
  intro t ht
  have h0 := mem_range.mp ht
  have fit := enough u pos (fun i => x (Fin.castLE h i)) t (by simpa using h0)
  have start : t ≤ (layers u (fun i => x (Fin.castLE h i))).length := by
    rw [List.length_drop] at fit
    omega
  rw [he,List.drop_append_of_le_length start,List.take_append_of_le_length fit]

def circle (b : ℕ) (f : List J → ℝ) (x : Fin (k+1) → A) :=
  ∑ a, scan u b f (rotate a x)

def mean (p : A → ℝ) := ∑ a, p a * (u a).length

theorem mean_pos (p : A → ℝ) (hp : ∑ a, p a=1) (nn : ∀ a, 0 ≤ p a)
    (pos : ∀ a, 1 ≤ (u a).length) : 1 ≤ mean u p := by
  unfold mean
  rw [←hp]
  exact sum_le_sum fun a _ => le_mul_of_one_le_right (nn a)
    (by exact_mod_cast pos a)

theorem numerator (pos : ∀ a, 1 ≤ (u a).length) (p : A → ℝ)
    (hp : ∑ a, p a = 1) (h : b+1≤k+1) (f : List J → ℝ) :
    avg p (circle u (k:=k) (b+1) f) =
    (k+1 : ℕ) * avg p (scan u (k:=b) (b+1) f) := by
  refine Eq.trans ?_ (all_starts p hp h (scan u (k:=b) (b+1) f))
  unfold avg
  refine sum_congr rfl ?_
  intro x _
  apply congrArg (fun y => mass p x * y)
  unfold circle
  exact sum_congr rfl (fun a _ => scan_prefix u pos h f (rotate a x))

theorem circle_mean (pos : ∀ a, 1 ≤ (u a).length) (p : A → ℝ)
    (hp : ∑ a, p a = 1) (h : b+1≤k+1) (f : List J → ℝ) :
    avg p (circle u (k:=k) (b+1) f) / ((k+1 : ℕ)*mean u p) =
      avg p (scan u (k:=b) (b+1) f) / mean u p := by
  rw [numerator u pos p hp h]
  exact mul_div_mul_left _ _ (by positivity)

theorem one_letter (p : A → ℝ) :
    avg p (scan u (k:=0) 1 (fun _ => 1)) = mean u p := by
  unfold avg mean
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) A) _ _ ?_
  intro x
  simp [mass,scan,Fin.prod_univ_succ]

theorem layer_card (x : Fin k → A) :
    (layers u x).length = ∑ i, (u (x i)).length := by
  induction k with
  | zero => simp [layers]
  | succ k ih =>
    rw [Fin.sum_univ_succ,layers,List.ofFn_succ,List.join_cons,List.length_append]
    exact congrArg (fun y => (u (x 0)).length+y) (ih (fun i => x i.succ))

theorem expected_length (pos : ∀ a, 1 ≤ (u a).length) (p : A → ℝ)
    (hp : ∑ a, p a = 1) (k : ℕ) :
    avg p (fun x : Fin (k+1) → A => ((layers u x).length : ℝ)) =
      (k+1 : ℕ)*mean u p := by
  have n := numerator u pos p hp (show 0+1 ≤ k+1 by omega) (fun _ => 1)
  rw [one_letter] at n
  refine Eq.trans ?_ n
  unfold avg
  refine sum_congr rfl ?_
  intro x _
  congr 1
  simp only [circle,scan,rotate,add_zero,sum_const,card_range,nsmul_eq_mul,mul_one]
  rw [layer_card,Nat.cast_sum]

end Layers

section Physical
open Words151 Pauli149 Return150 Tile148 Mirror150
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {n : ℕ} {l : List I} {M : Mat I} {z : ℝ}

abbrev Letter (n : ℕ) (l : List I) := ↥(words n l)
def depart (a : Letter n l) : List (Config I) := plus::a.val
theorem depart_pos (a : Letter n l) : 1 ≤ (depart a).length := by simp [depart]
def law (M : Mat I) (z : ℝ) (a : Letter n l) :=
  z^travel a.val * weight M plus plus a.val

theorem law_sum (root : test n l M z=1) : ∑ a : Letter n l, law M z a = 1 := by
  rw [first_return_sum] at root
  exact (sum_coe_sort (words n l)
    (fun w => z^travel w * weight M plus plus w)).trans root

theorem law_nonneg (nn : Positive M) (hz : 0≤z) (a : Letter n l) : 0 ≤ law M z a := by
  have h (w : List (Config I)) (i : Config I) : 0 ≤ weight M plus i w := by
    induction w generalizing i with
    | nil => exact nn _ _
    | cons x r ih =>
      rw [weight]
      exact mul_nonneg (nn _ _) (ih x)
  exact mul_nonneg (pow_nonneg hz _) (h _ _)

theorem stationary (root : test n l M z=1) (h : b+1≤k+1)
    (f : List (Config I) → ℝ) :
    let p : Letter n l → ℝ := law M z
    avg p (circle depart (k:=k) (b+1) f) / ((k+1 : ℕ)*mean depart p) =
      avg p (scan depart (k:=b) (b+1) f) / mean depart p :=
  circle_mean depart depart_pos _ (law_sum root) h f

def coded (x : Fin k → Letter n l) :=
  spell plus (List.ofFn (fun i => (x i).val))

theorem coded_split (x : Fin (k+1) → Letter n l) :
    coded x = (x 0).val ++ plus::coded (fun i => x i.succ) := by
  unfold coded
  rw [List.ofFn_succ,spell]

theorem departure_identity (x : Fin k → Letter n l) :
    layers depart x ++ [plus] = plus :: coded x := by
  induction k with
  | zero => simp [layers,coded,spell]
  | succ k ih =>
    rw [coded_split,layers,List.ofFn_succ,List.join_cons]
    have h := ih (fun i => x i.succ)
    simp only [layers] at h
    rw [List.append_assoc,h]
    rfl

theorem coded_pack (x : Fin k → Letter n l) :
    coded x ∈ pack plus (words n l) k := by
  induction k with
  | zero => simp [coded,pack,spell]
  | succ k ih =>
    rw [pack,mem_via,coded_split]
    exact ⟨_,(x 0).property,_,ih (fun i => x i.succ),rfl⟩

theorem coded_injective : Function.Injective (coded (n:=n) (l:=l) (k:=k)) := by
  intro x y same
  induction k with
  | zero => exact funext fun i => Fin.elim0 i
  | succ k ih =>
    rw [coded_split,coded_split] at same
    have p := avoid_one (word_bound n l _ (x 0).property).2.2
    have q := avoid_one (word_bound n l _ (y 0).property).2.2
    obtain ⟨a,_,b⟩ := split_first (x:=plus) (y:=plus) p q (by simp) (by simp) same
    have t := ih b
    funext i
    exact Fin.cases (Subtype.ext a) (fun j => congrFun t j) i

theorem coded_onto (w : List (Config I)) (h : w ∈ pack plus (words n l) k) :
    ∃ x : Fin k → Letter n l, coded x=w := by
  induction k generalizing w with
  | zero =>
    obtain rfl : w=[] := mem_singleton.mp h
    exact ⟨fun i => Fin.elim0 i,by simp [coded,spell]⟩
  | succ k ih =>
    rw [pack,mem_via] at h
    obtain ⟨a,ha,b,hb,rfl⟩ := h
    obtain ⟨x,rfl⟩ := ih b hb
    refine ⟨Fin.cons (⟨a,ha⟩ : Letter n l) x,?_⟩
    rw [coded_split]
    simp

theorem coded_mass (M : Mat I) (z : ℝ) (x : Fin k → Letter n l) :
    mass (law M z) x = z^(coded x).length * productPath M plus (coded x) := by
  rw [←product_scale,coded,product_spell,List.map_ofFn,List.prod_ofFn]
  exact prod_congr rfl (fun i _ => (weight_scale M z plus plus (x i).val).symm)

theorem avg_pack (M : Mat I) (z : ℝ) (n k : ℕ) (l : List I)
    (f : List (Config I) → ℝ) :
    avg (law M z) (fun x : Fin k → Letter n l => f (coded x)) =
      ∑ w ∈ pack plus (words n l) k, z^w.length * productPath M plus w * f w := by
  unfold avg
  refine sum_bij (fun x _ => coded x) (fun x _ => coded_pack x)
    (fun _ _ _ _ e => coded_injective e) ?_ ?_
  · intro w hw
    obtain ⟨x,rfl⟩ := coded_onto w hw
    exact ⟨x,mem_univ _,rfl⟩
  · intro x _
    rw [coded_mass]

theorem pack_length_mean (root : test n l M z=1) (k : ℕ) :
    (∑ w ∈ pack plus (words n l) (k+1), z^w.length * productPath M plus w * w.length)
      = (k+1 : ℕ)*mean depart (law (n:=n) (l:=l) M z) := by
  rw [← avg_pack M z n (k+1) l (fun w => (w.length : ℝ))]
  have eq (x : Fin (k+1) → Letter n l) : (coded x).length=(layers depart x).length := by
    have h := congrArg List.length (departure_identity x)
    simp at h
    exact h.symm
  simp only [eq]
  exact expected_length depart depart_pos _ (law_sum root) k

end Physical

#print axioms normalized
#print axioms marginal
#print axioms exchangeable
#print axioms one_start
#print axioms all_starts
#print axioms enough
#print axioms scan_prefix
#print axioms mean_pos
#print axioms numerator
#print axioms circle_mean
#print axioms expected_length
#print axioms law_sum
#print axioms law_nonneg
#print axioms stationary
#print axioms departure_identity
#print axioms coded_injective
#print axioms coded_onto
#print axioms avg_pack
#print axioms pack_length_mean

end Words151Mean
