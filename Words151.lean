import ReturnTest150

/-! Exact word expansion for nested positive-length first returns. -/
open Finset Mirror150 Return150 Tile148 Pauli149
open scoped BigOperators Matrix
noncomputable section
namespace Words151

variable {J : Type*} [Fintype J] [DecidableEq J]

-- Words contain the INTERNAL vertices only. [] is one edge.
abbrev Lang (J : Type*) := J → J → Finset (List J)
def travel (w : List J) := w.length + 1
def blocks (s : J → Bool) (w : List J) := (w.filter s).length + 1
def avoid (s : J → Bool) (w : List J) := ∀ x ∈ w, s x=false
def valid (A : Lang J) (s : J → Bool) (d : ℕ) :=
  ∀ i j w, w ∈ A i j → s i=true ∧ s j=true ∧ avoid s w ∧ travel w ≤ d

variable {s p : J → Bool} {a b c e : List J} {i j x y : J} {A : Lang J} {d : ℕ}

theorem split_first (ha : avoid s a) (hb : avoid s b)
    (hx : s x=true) (hy : s y=true) (same : a ++ x::c = b ++ y::e) :
    a=b ∧ x=y ∧ c=e := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact ⟨rfl,List.cons.inj same⟩
    | cons v t =>
      have xv := (List.cons.inj same).1
      have bad := hb v (by simp)
      rw [←xv,hx] at bad
      contradiction
  | cons u r ih =>
    cases b with
    | nil =>
      have uy := (List.cons.inj same).1
      have bad := ha u (by simp)
      rw [uy,hy] at bad
      contradiction
    | cons v t =>
      have k := List.cons.inj same
      obtain ⟨m,n⟩ := ih (fun z hz => ha z (List.mem_cons_of_mem _ hz))
        (fun z hz => hb z (List.mem_cons_of_mem _ hz)) k.2
      exact ⟨congrArg₂ List.cons k.1 m,n⟩

theorem empty_filter (ha : avoid s a) : a.filter s=[] := by
  induction a with
  | nil => rfl
  | cons x w ih =>
    simp [List.filter,ha x (by simp),ih (fun z hz => ha z (List.mem_cons_of_mem _ hz))]

theorem travel_join (a c : List J) (x : J) :
    travel (a ++ x::c) = travel a + travel c := by
  simp only [travel,List.length_append,List.length_cons]
  omega

theorem blocks_join (ha : avoid s a) (hx : s x=true) (c : List J) :
    blocks s (a ++ x::c) = blocks s c + 1 := by
  simp [blocks,List.filter_append,empty_filter ha,hx]

-- Each prefix and remainder are separated by an old-sector vertex.
def via (U V : Finset (List J)) (x : J) :=
  (U ×ˢ V).image (fun r => r.1 ++ x::r.2)

theorem mem_via {U V : Finset (List J)} {w : List J} :
    w ∈ via U V x ↔ ∃ a ∈ U, ∃ b ∈ V, a ++ x::b = w := by
  simp [via,Finset.mem_image,Prod.exists,Finset.mem_product,and_assoc]

def misses (p : J → Bool) : Finset J := univ.filter (fun x => p x=false)

def seek (A : Lang J) (p : J → Bool) : ℕ → Lang J
  | 0 => fun _ _ => ∅
  | n+1 => fun i j =>
    (if p j then A i j else ∅) ∪
      (misses p).biUnion (fun x => via (A i x) (seek A p n x j) x)

def narrow (A : Lang J) (p : J → Bool) (n : ℕ) : Lang J :=
  fun i j => if p i then seek A p n i j else ∅

theorem seek_spec (ok : valid A s d) (p : J → Bool) (n : ℕ)
    (i j : J) (w : List J) (hw : w ∈ seek A p n i j) :
    s i=true ∧ s j=true ∧ p j=true ∧ avoid (fun x => s x && p x) w ∧
    blocks s w ≤ n ∧ travel w ≤ blocks s w * d := by
  induction n generalizing i w with
  | zero => simp [seek] at hw
  | succ n ih =>
    rw [seek,mem_union] at hw
    rcases hw with hw|hw
    · split at hw
      · rename_i hp
        obtain ⟨si,sj,ha,t⟩ := ok i j w hw
        refine ⟨si,sj,hp,?_,?_,?_⟩
        · intro x h
          simp [ha x h]
        · simp [blocks,empty_filter ha]
        · simpa [blocks,empty_filter ha] using t
      · simp at hw
    · obtain ⟨x,mx,hx⟩ := mem_biUnion.mp hw
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_via.mp hx
      obtain ⟨si,sx,skip,t⟩ := ok i x a ha
      obtain ⟨_,sj,pj,skipb,u,v⟩ := ih x b hb
      have px := (mem_filter.mp mx).2
      rw [blocks_join skip sx,travel_join]
      refine ⟨si,sj,pj,?_,by omega,?_⟩
      · intro z hz
        rcases List.mem_append.mp hz with h|h
        · simp [skip z h]
        · rcases List.mem_cons.mp h with h|h
          · simp [h,px]
          · exact skipb z h
      · rw [Nat.succ_mul]
        omega

theorem valid_narrow (ok : valid A s d) (p : J → Bool) (n : ℕ) :
    valid (narrow A p n) (fun x => s x && p x) (n*d) := by
  intro i j w hw
  unfold narrow at hw
  split at hw
  · rename_i hi
    obtain ⟨si,sj,pj,h,c,t⟩ := seek_spec ok p n i j w hw
    exact ⟨by simp [si,hi],by simp [sj,pj],h,t.trans (Nat.mul_le_mul_right _ c)⟩
  · simp at hw

theorem cross (ok : valid A s d) (B : Lang J) (i j : J) (p : J → Bool) :
    (↑(misses p) : Set J).PairwiseDisjoint (fun x => via (A i x) (B x j) x) := by
  intro x _ y _ ne
  apply disjoint_left.mpr
  intro w h k
  obtain ⟨a,ha,c,_,rfl⟩ := mem_via.mp h
  obtain ⟨b,hb,e,_,eq⟩ := mem_via.mp k
  obtain ⟨_,sx,sa,_⟩ := ok _ _ _ ha
  obtain ⟨_,sy,sb,_⟩ := ok _ _ _ hb
  exact ne (split_first sa sb sx sy eq.symm).2.1

theorem direct_disjoint (ok : valid A s d) (B : Lang J) (i j : J) (p : J → Bool) :
    Disjoint (if p j then A i j else ∅)
      ((misses p).biUnion (fun x => via (A i x) (B x j) x)) := by
  apply disjoint_left.mpr
  intro w h k
  obtain ⟨x,_,hx⟩ := mem_biUnion.mp k
  obtain ⟨a,ha,c,_,rfl⟩ := mem_via.mp hx
  split at h
  · have bad := (ok _ _ _ h).2.2.1 x (by simp)
    rw [(ok _ _ _ ha).2.1] at bad
    contradiction
  · simp at h

-- The actual transition product, including both endpoint edges.
def weight (M : Sq J) (j : J) : J → List J → ℝ
  | i, [] => M i j
  | i, x::w => M i x * weight M j x w

def eval (M : Sq J) (A : Lang J) : Sq J :=
  fun i j => ∑ w ∈ A i j, weight M j i w

theorem weight_join (M : Sq J) (i x j : J) (a b : List J) :
    weight M j i (a ++ x::b) = weight M x i a * weight M j x b := by
  induction a generalizing i with
  | nil => rfl
  | cons u r ih =>
    change M i u * weight M j u (r ++ x::b) = _
    rw [ih,weight,mul_assoc]

theorem weight_scale (M : Sq J) (z : ℝ) (j i : J) (a : List J) :
    weight (z • M) j i a = z^travel a * weight M j i a := by
  induction a generalizing i with
  | nil => simp [weight,travel]
  | cons x r ih =>
    rw [weight,ih,weight,show travel (x::r)=travel r+1 by rfl,pow_succ]
    simp only [Matrix.smul_apply,smul_eq_mul]
    ring

theorem via_eval (ok : valid A s d) (M : Sq J) (B : Lang J) (i x j : J) :
    ∑ w ∈ via (A i x) (B x j) x, weight M j i w =
      eval M A i x * eval M B x j := by
  rw [via,sum_image]
  · rw [sum_product,eval,eval,sum_mul]
    simp only [weight_join,mul_sum]
  · intro u hu v hv eq
    obtain ⟨_,sx,sa,_⟩ := ok _ _ _ (mem_product.mp hu).1
    obtain ⟨_,sy,sb,_⟩ := ok _ _ _ (mem_product.mp hv).1
    obtain ⟨h,_,k⟩ := split_first sa sb sx sy eq
    exact Prod.ext h k

theorem eval_seek (ok : valid A s d) (M : Sq J) (p : J → Bool) (n : ℕ) :
    eval M (seek A p n) = visit (eval M A) p n := by
  induction n with
  | zero => ext; simp [eval,seek,visit]
  | succ n ih =>
    rw [Return150.step,←ih]
    ext i j
    rw [Matrix.add_apply,gate,Matrix.mul_diagonal,Matrix.mul_apply]
    change (∑ w ∈ seek A p (n+1) i j, weight M j i w) = _
    rw [seek,sum_union (direct_disjoint ok _ _ _ _),sum_biUnion (cross ok _ _ _ _)]
    simp only [via_eval ok,gate,Matrix.mul_diagonal]
    congr 1
    · cases p j <;> simp [eval]
    · rw [misses,sum_filter]
      refine sum_congr rfl ?_
      intro x _
      cases h : p x <;> simp [off,h]

theorem eval_narrow (ok : valid A s d) (M : Sq J) (p : J → Bool) (n : ℕ) :
    eval M (narrow A p n) = Return150.cut (eval M A) p n := by
  rw [Return150.cut,← eval_seek ok M p n]
  ext i j
  rw [gate,Matrix.diagonal_mul]
  cases h : p i <;> simp [eval,narrow,h]

-- Start from one word per matrix entry, with no internal vertices.
def atom : Lang J := fun _ _ => {[]}

theorem valid_atom : valid (atom (J:=J)) (fun _ => true) 1 := by
  intro i j w h
  obtain rfl := mem_singleton.mp h
  simp [avoid,travel]

theorem eval_atom (M : Sq J) : eval M atom=M := by
  ext i j
  simp [eval,atom,weight]

section ConfigWords
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "X" => Config I

def run (n : ℕ) (A : Lang X) : List I → Lang X
  | [] => A
  | i::l => run n (narrow A (pin i) n) l

theorem valid_run {A : Lang X} {s : X → Bool} (ok : valid A s d)
    (n : ℕ) (l : List I) :
    valid (run n A l) (passed s l) (n^l.length*d) := by
  induction l generalizing d A s with
  | nil => simpa [run,passed] using ok
  | cons i l ih =>
    rw [run,passed,List.length_cons,pow_succ,mul_assoc]
    exact ih (valid_narrow ok (pin i) n)

theorem eval_run {A : Lang X} {s : X → Bool} (ok : valid A s d)
    (M : Mat I) (n : ℕ) (l : List I) :
    eval M (run n A l) = process n (eval M A) l := by
  induction l generalizing d A s with
  | nil => rfl
  | cons i l ih =>
    rw [run,process,ih (valid_narrow ok _ _),eval_narrow ok]

def words (n : ℕ) (l : List I) : Finset (List X) := run n atom l plus plus

theorem word_bound (n : ℕ) (l : List I) (w : List X) (hw : w ∈ words n l) :
    1 ≤ travel w ∧ travel w ≤ n^l.length ∧ plus ∉ w := by
  obtain ⟨_,_,h,t⟩ := valid_run valid_atom n l plus plus w hw
  refine ⟨by unfold travel; omega,by simpa using t,?_⟩
  intro hp
  have bad := h plus hp
  rw [retained] at bad
  contradiction

theorem first_return_sum (n : ℕ) (l : List I) (M : Mat I) (z : ℝ) :
    test n l M z = ∑ w ∈ words n l, z^travel w * weight M plus plus w := by
  have e := eval_run valid_atom (z • M) n l
  rw [eval_atom] at e
  rw [test,←e]
  simp only [eval,words,weight_scale]

end ConfigWords

-- Unlike internal words, a spelling records the final vertex of
-- each positive-length return. The starting vertex remains implicit.
def spell (o : J) : List (List J) → List J
  | [] => []
  | a::t => a ++ o::spell o t

def productPath (M : Sq J) : J → List J → ℝ
  | _, [] => 1
  | i, x::t => M i x * productPath M x t

def pack (o : J) (U : Finset (List J)) : ℕ → Finset (List J)
  | 0 => {[]}
  | k+1 => via U (pack o U k) o

variable {U : Finset (List J)} {o : J} {l r : List (List J)}

theorem avoid_one (h : o ∉ a) : avoid (fun x => decide (x=o)) a := by
  intro x hx
  have n : x ≠ o := fun e => h (e ▸ hx)
  simp [n]

theorem decode (free : ∀ a ∈ U, o ∉ a) (left : ∀ a ∈ l, a ∈ U)
    (right : ∀ a ∈ r, a ∈ U) (same : spell o l = spell o r) :
    l=r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons b r => simp [spell] at same
  | cons a l ih =>
    cases r with
    | nil => simp [spell] at same
    | cons b r =>
      obtain ⟨h,_,e⟩ := split_first
        (avoid_one (free a (left _ (by simp))))
        (avoid_one (free b (right _ (by simp))))
        (by simp) (by simp) (show a ++ o::spell o l = b ++ o::spell o r from same)
      exact congrArg₂ List.cons h (ih (fun w hw => left _ (List.mem_cons_of_mem _ hw))
        (fun w hw => right _ (List.mem_cons_of_mem _ hw)) e)

theorem spell_length (o : J) (l : List (List J)) :
    (spell o l).length = (l.map travel).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [spell,List.length_append,List.length_cons,ih,
      List.map_cons,List.sum_cons,travel]
    omega

theorem pack_iff (o : J) (U : Finset (List J)) (k : ℕ) (w : List J) :
    w ∈ pack o U k ↔ ∃ l : List (List J),
      l.length=k ∧ (∀ a ∈ l, a ∈ U) ∧ spell o l=w := by
  induction k generalizing w with
  | zero => simp [pack,spell,eq_comm]
  | succ k ih =>
    rw [pack,mem_via]
    constructor
    · rintro ⟨a,ha,b,hb,rfl⟩
      obtain ⟨l,hl,f,rfl⟩ := (ih b).mp hb
      refine ⟨a::l,by simp [hl],?_,rfl⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|h
      · exact ha
      · exact f z h
    · rintro ⟨l,hl,f,rfl⟩
      cases l with
      | nil => simp at hl
      | cons a l =>
        refine ⟨a,f a (by simp),spell o l,(ih _).mpr ⟨l,?_,?_,rfl⟩,rfl⟩
        · simpa using hl
        · exact fun z hz => f z (List.mem_cons_of_mem _ hz)

theorem unique_word_count (free : ∀ a ∈ U, o ∉ a) {k k' : ℕ}
    {w : List J} (h : w ∈ pack o U k) (h' : w ∈ pack o U k') : k=k' := by
  obtain ⟨l,hl,f,rfl⟩ := (pack_iff _ _ _ _).mp h
  obtain ⟨r,hr,g,e⟩ := (pack_iff _ _ _ _).mp h'
  have same := decode free g f e
  exact hl.symm.trans ((congrArg List.length same.symm).trans hr)

theorem product_join (M : Sq J) (i o : J) (a t : List J) :
    productPath M i (a ++ o::t) = weight M o i a * productPath M o t := by
  induction a generalizing i with
  | nil => rfl
  | cons x r ih =>
    change M i x * productPath M x (r ++ o::t) = _
    rw [ih,weight,mul_assoc]

theorem product_spell (M : Sq J) (o : J) (l : List (List J)) :
    productPath M o (spell o l) = (l.map (weight M o o)).prod := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [spell,product_join,ih,List.map_cons,List.prod_cons]

theorem product_scale (M : Sq J) (z : ℝ) (o : J) (w : List J) :
    productPath (z • M) o w = z^w.length * productPath M o w := by
  induction w generalizing o with
  | nil => simp [productPath]
  | cons x r ih =>
    rw [productPath,ih,productPath,List.length_cons,pow_succ]
    simp only [Matrix.smul_apply,smul_eq_mul]
    ring

theorem pack_eval (free : ∀ a ∈ U, o ∉ a) (M : Sq J) (k : ℕ) :
    (∑ a ∈ U, weight M o o a)^k =
      ∑ w ∈ pack o U k, productPath M o w := by
  induction k with
  | zero => simp [pack,productPath]
  | succ k ih =>
    rw [pow_succ',ih,pack,via,sum_image]
    · rw [sum_product,sum_mul]
      simp only [product_join,mul_sum]
    · intro u hu v hv eq
      have h := avoid_one (free u.1 (mem_product.mp hu).1)
      have g := avoid_one (free v.1 (mem_product.mp hv).1)
      obtain ⟨a,_,b⟩ := split_first (x:=o) (y:=o) h g (by simp) (by simp) eq
      exact Prod.ext a b

theorem power_sum {I : Type*} [Fintype I] [DecidableEq I] (n : ℕ) (l : List I)
    (M : Mat I) (z : ℝ) (k : ℕ) :
    (test n l M z)^k =
    ∑ w ∈ pack plus (words n l) k, z^w.length * productPath M plus w := by
  have free : ∀ a ∈ words n l, plus ∉ a := fun a ha => (word_bound n l a ha).2.2
  have e := pack_eval free (z • M) k
  simp only [weight_scale,product_scale] at e
  rw [first_return_sum]
  exact e

theorem pack_bound {I : Type*} [Fintype I] [DecidableEq I] (n : ℕ) (l : List I)
    (k : ℕ) (w : List (Config I)) (hw : w ∈ pack plus (words n l) k) :
    k ≤ w.length ∧ w.length ≤ k*n^l.length := by
  induction k generalizing w with
  | zero =>
    have h : w=[] := mem_singleton.mp hw
    simp [h]
  | succ k ih =>
    rw [pack,mem_via] at hw
    obtain ⟨a,ha,b,hb,rfl⟩ := hw
    obtain ⟨p,q⟩ := ih b hb
    obtain ⟨_,t,_⟩ := word_bound n l a ha
    unfold travel at t
    rw [List.length_append,List.length_cons,Nat.succ_mul]
    omega

-- k=0 gives the empty spelling. For positive k, keep only the
-- prescribed last vertex, regardless of the number of returns.
theorem pack_ends (o : J) (U : Finset (List J)) (k : ℕ) (w : List J)
    (hw : w ∈ pack o U (k+1)) : ∃ t, w=t++[o] := by
  induction k generalizing w with
  | zero =>
    rw [pack,mem_via] at hw
    obtain ⟨a,_,b,hb,rfl⟩ := hw
    have e : b=[] := mem_singleton.mp hb
    exact ⟨a,by rw [e]⟩
  | succ k ih =>
    rw [pack,mem_via] at hw
    obtain ⟨a,_,b,hb,rfl⟩ := hw
    obtain ⟨r,rfl⟩ := ih b hb
    exact ⟨a++o::r,by simp [List.append_assoc]⟩

-- Index m counts the free intermediate layers of an unconstrained
-- bridge. The number of physical transfer steps is m+1.
def bridges (j : J) : ℕ → Finset (List J)
  | 0 => {[j]}
  | m+1 => univ.biUnion (fun x => (bridges j m).image (List.cons x))

theorem bridge_iff (j : J) (m : ℕ) (w : List J) :
    w ∈ bridges j m ↔ ∃ t, t.length=m ∧ w=t++[j] := by
  induction m generalizing w with
  | zero => simp [bridges]
  | succ m ih =>
    rw [bridges,mem_biUnion]
    constructor
    · rintro ⟨x,_,h⟩
      obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      obtain ⟨t,ht,rfl⟩ := (ih u).mp hu
      exact ⟨x::t,by simp [ht],rfl⟩
    · rintro ⟨t,ht,rfl⟩
      cases t with
      | nil => simp at ht
      | cons x r =>
        exact ⟨x,mem_univ _,mem_image.mpr
          ⟨r++[j],(ih _).mpr ⟨r,by simpa using ht,rfl⟩,rfl⟩⟩

theorem bridge_sum (M : Sq J) (i j : J) (m : ℕ) :
    ∑ w ∈ bridges j m, productPath M i w = (M^(m+1)) i j := by
  induction m generalizing i with
  | zero => simp [bridges,productPath]
  | succ m ih =>
    rw [bridges,sum_biUnion,pow_succ' M (m+1),Matrix.mul_apply]
    · refine sum_congr rfl ?_
      intro x _
      rw [sum_image]
      · simp only [productPath,←mul_sum,ih]
      · intro a _ b _ h
        exact (List.cons.inj h).2
    · intro x _ y _ ne
      apply disjoint_left.mpr
      intro w ha hb
      obtain ⟨a,_,rfl⟩ := mem_image.mp ha
      obtain ⟨b,_,e⟩ := mem_image.mp hb
      exact ne (List.cons.inj e.symm).1

theorem pack_subset (o : J) (U : Finset (List J)) (k m : ℕ) :
    (pack o U (k+1)).filter (fun w => w.length=m+1) ⊆ bridges o m := by
  intro w h
  obtain ⟨hw,hl⟩ := mem_filter.mp h
  obtain ⟨t,rfl⟩ := pack_ends o U k w hw
  exact (bridge_iff _ _ _).mpr ⟨t,by simpa using hl,rfl⟩

theorem bridge_major (o : J) (U : Finset (List J)) (k m : ℕ) (f : List J → ℝ)
    (nn : ∀ w ∈ bridges o m, 0 ≤ f w) :
    (∑ w ∈ (pack o U (k+1)).filter (fun w => w.length=m+1), f w)
      ≤ ∑ w ∈ bridges o m, f w :=
  sum_le_sum_of_subset_of_nonneg (pack_subset o U k m) (fun w h _ => nn w h)

-- Grouping by actual length uses each path exactly once.
theorem by_length (S : Finset (List J)) (N : ℕ) (f : List J → ℝ)
    (h : ∀ w ∈ S, 1 ≤ w.length ∧ w.length ≤ N) :
    ∑ w ∈ S, f w = ∑ m ∈ range N, ∑ w ∈ S.filter (fun w => w.length=m+1), f w := by
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro w hw
  obtain ⟨lo,hi⟩ := h w hw
  symm
  rw [sum_eq_single_of_mem (w.length-1) (mem_range.mpr (by omega))]
  · rw [if_pos (by omega)]
  · intro m _ ne
    rw [if_neg (by omega)]

theorem half_series (N : ℕ) :
    ∑ m ∈ range N, (1/2 : ℝ)^(m+1) = 1-(1/2 : ℝ)^N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,pow_succ]
    ring

theorem half_bound {I : Type*} [Fintype I] [DecidableEq I] (n : ℕ) (l : List I)
    (k : ℕ) (f : List (Config I) → ℝ)
    (nn : ∀ m, ∀ w ∈ bridges plus m, 0 ≤ f w)
    (bound : ∀ m, (∑ w ∈ bridges plus m, f w) ≤ (1/2 : ℝ)^(m+1)) :
    ∑ w ∈ pack plus (words n l) (k+1), f w ≤ 1 := by
  let N := (k+1)*n^l.length
  have len (w : List (Config I)) (hw : w ∈ pack plus (words n l) (k+1)) :
      1 ≤ w.length ∧ w.length ≤ N := by
    obtain ⟨lo,hi⟩ := pack_bound n l (k+1) w hw
    exact ⟨by omega,hi⟩
  rw [by_length _ N _ len]
  refine le_trans (sum_le_sum (fun m _ =>
    (bridge_major plus (words n l) k m f (nn m)).trans (bound m))) ?_
  rw [half_series]
  exact sub_le_self _ (pow_nonneg (by norm_num) _)

#print axioms split_first
#print axioms seek_spec
#print axioms valid_narrow
#print axioms direct_disjoint
#print axioms cross
#print axioms via_eval
#print axioms valid_run
#print axioms eval_run
#print axioms word_bound
#print axioms first_return_sum
#print axioms decode
#print axioms spell_length
#print axioms pack_iff
#print axioms unique_word_count
#print axioms product_spell
#print axioms power_sum
#print axioms pack_bound
#print axioms pack_ends
#print axioms bridge_iff
#print axioms bridge_sum
#print axioms pack_subset
#print axioms bridge_major
#print axioms by_length
#print axioms half_bound

end Words151
