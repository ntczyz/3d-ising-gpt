import Words151Rank
import Fold151RankMean
open Finset Mirror150 Tile148 Pauli149 Words151 Bridge151 Local151 Fold151Rank
open scoped BigOperators
noncomputable section
namespace Words151Rank

section Generic
variable {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E]
variable {G : Graph S E}

-- A local test may retain any exterior event in its value.
def outside (v : S) (g : Config S → ℝ) :=
  ∀ x y, (∀ j, j≠v → x j=y j) → g x=g y

def residualSite (G : Graph S E) (v : S) (g : Config S → ℝ) (x : Config S) :=
  gap (field G x v) (g x) (x v)

theorem site_zero {v : S} (ok : separate G {v}) {g : Config S → ℝ}
    (ext : outside v g) : ∑ x, W G x * residualSite G v g x = 0 := by
  let C := ({v} : Finset S)
  let z : C := ⟨v,mem_singleton_self v⟩
  letI : Unique ↥C := ⟨⟨z⟩,fun a => Subtype.ext (mem_singleton.mp a.property)⟩

  have local_sum (x : Config S) :
      ∑ s : Config C, W G (fill C x s) * residualSite G v g (fill C x s) = 0 := by
    have adjust (s : Config C) :
        W G (fill C x s) * residualSite G v g (fill C x s) =
        (∏ e, outer G C x e) * (field G x v (s z) * gap (field G x v) (g x) (s z)) := by
      have eg : g (fill C x s) = g x :=
        ext _ _ (fun j h => by simp [fill,C,h])
      have ev : (fill C x s) v = s z := by simp [fill,C,z]
      have field_eq : field G (fill C x s) v = field G x v := field_fixed ok x s z
      rw [residualSite,eg,ev,field_eq,factor ok,Fintype.prod_unique (fun i : C => field G x i.val (s i))]
      rw [mul_assoc]
      rfl
    simp only [adjust,←mul_sum]
    have t := (Equiv.funUnique C Bool).sum_comp
      (fun b => field G x v b * gap (field G x v) (g x) b)
    simp only [Equiv.funUnique_apply,centered (field_pos G x v)] at t
    exact mul_eq_zero_of_right _ t
  have h := regroup C (fun x => W G x * residualSite G v g x)
  simp only [local_sum,sum_const_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left
    (by exact_mod_cast (Fintype.card_pos (α:=Config C)).ne')

end Generic

section Slab
variable {I E : Type*} [Fintype I] [DecidableEq I] [Fintype E]
variable {n k m : ℕ} {l : List I}
variable {G : Graph (Slab m I) E}
local notation "SlabConfig" => Config (Slab m I)

def accepted (l : List I) (n k : ℕ) (m : ℕ) :=
  univ.filter (fun x : Config (Slab m I) => word x ∈ pack plus (words n l) k)

def inspected (l : List I) (x : SlabConfig) (t : Fin m) :=
  (l.take (rank l (slice x t))).toFinset

theorem safe_zero (all : ∀ i, i∈l) {v : Slab m I} (ok : separate G {v})
    {g : SlabConfig → ℝ} (ext : outside v g) (n k : ℕ) :
    ∑ x ∈ accepted l n k m,
      W G x * (if v.2 ∈ inspected l x v.1 then 0 else residualSite G v g x) = 0 := by
  let h : SlabConfig → ℝ := fun x =>
    if v.2 ∉ inspected l x v.1 ∧ word x ∈ pack plus (words n l) k then g x else 0
  have he : outside v h := by
    intro x y e
    have eq := safe_invariant (C:={v}) (X:=x) (Y:=y) (n:=n) (k:=k) all
      (fun j hj => e j (by simpa using hj))
    simp only [mem_singleton,forall_eq,safe,allowed] at eq
    simp only [h,inspected,List.mem_toFinset,eq,ext x y e]
  refine Eq.trans ?_ (site_zero ok he)
  unfold accepted
  rw [sum_filter]
  refine sum_congr rfl ?_
  intro x _
  by_cases hx : word x ∈ pack plus (words n l) k <;>
    by_cases hv : v.2 ∈ inspected l x v.1 <;>
      simp only [residualSite,h,hx,hv,gap] <;> simp

theorem charged (all : ∀ i, i∈l) {v : Slab m I} (ok : separate G {v})
    {g : SlabConfig → ℝ} (ext : outside v g) (n k : ℕ) :
    ∑ x ∈ accepted l n k m, W G x * residualSite G v g x =
      ∑ x ∈ accepted l n k m,
      W G x * (if v.2 ∈ inspected l x v.1 then residualSite G v g x else 0) := by
  apply sub_eq_zero.mp
  rw [←sum_sub_distrib]
  refine Eq.trans ?_ (safe_zero all ok ext n k)
  apply sum_congr rfl
  intro x _
  split <;> simp

theorem per_layer (all : ∀ i, i∈l) (t : Fin m) (ok : ∀ i, separate G {(t,i)})
    (g : I → SlabConfig → ℝ) (ext : ∀ i, outside (t,i) (g i))
    (bound : ∀ i x, |g i x| ≤ 1) (n k : ℕ) :
    |∑ x ∈ accepted l n k m, W G x * ∑ i, residualSite G (t,i) (g i) x| ≤
    ∑ x ∈ accepted l n k m, W G x * rank l (slice x t) := by
  simp only [mul_sum]
  rw [sum_comm]
  simp_rw [fun i => charged all (ok i) (ext i) n k]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro x _
  simp only [←mul_sum,←sum_filter,filter_mem_eq_inter,univ_inter,abs_mul]
  have pos : 0 ≤ W G x := prod_nonneg (fun e _ => (G.pos e _ _).le)
  rw [abs_of_nonneg pos]
  apply mul_le_mul_of_nonneg_left _ pos
  apply (abs_sum_le_sum_abs _ _).trans
  have count := unsafe_count l x t
  calc
    _ ≤ ∑ _i ∈ inspected l x t, (1:ℝ) :=
      sum_le_sum (fun i _ => bounded (field_pos G x (t,i)) (bound i x) _)
    _ = ((inspected l x t).card:ℝ) := by simp
    _ ≤ _ := by exact_mod_cast count

theorem all_layers (all : ∀ i, i∈l) (ok : ∀ v, separate G {v})
    (g : Slab m I → SlabConfig → ℝ) (ext : ∀ v, outside v (g v))
    (bound : ∀ v x, |g v x| ≤ 1) (n k : ℕ) :
    |∑ x ∈ accepted l n k m, W G x *
      ∑ t, ∑ i, residualSite G (t,i) (g (t,i)) x| ≤
    ∑ x ∈ accepted l n k m, W G x * ∑ t, (rank l (slice x t):ℝ) := by
  simp only [mul_sum]
  rw [sum_comm, sum_comm (s:=accepted l n k m)]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum ?_
  intro t _
  simpa only [mul_sum] using per_layer all t (fun i => ok (t,i)) (fun i => g (t,i))
    (fun i => ext (t,i)) (fun i => bound (t,i)) n k

end Slab

section Physical
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {m n k : ℕ} {l : List I} {E : Finset (I × I)}

theorem selected_sum (n k m : ℕ) (l : List I) (f : List (Config I) → ℝ) :
    ∑ w ∈ (pack plus (words n l) (k+1)).filter (fun w => w.length=m+1), f w =
    ∑ x ∈ accepted l n (k+1) m, f (word x) := by
  have sub := pack_subset (plus (I:=I)) (words n l) k m
  have h : (pack plus (words n l) (k+1)).filter (fun w => w.length=m+1) =
      (bridges plus m).filter (fun w => w ∈ pack plus (words n l) (k+1)) := by
    ext w
    refine ⟨fun hw => mem_filter.mpr ⟨sub hw,(mem_filter.mp hw).1⟩,?_⟩
    intro hw
    obtain ⟨a,b⟩ := mem_filter.mp hw
    obtain ⟨t,ht,rfl⟩ := (bridge_iff ..).mp a
    exact mem_filter.mpr ⟨b,by simp [ht]⟩
  rw [h,sum_filter,←reindex,accepted,sum_filter]

theorem rank_sum (l : List I) (x : Config (Slab m I)) :
    value l (word x) = (∑ t, (rank l (slice x t):ℝ)) + rank l plus := by
  simp [value,score,word_eq,List.sum_append,List.map_ofFn,List.sum_ofFn,Nat.cast_sum]

theorem separate_single (t q : ℝ) (ht : 0<t) (lt : t<1) (hq : 0<q)
    (loopless : ∀ p ∈ E, p.1≠p.2) (v : Slab m I) :
    separate (slabGraph t q ht lt hq E m) {v} := by
  intro e huv hvu
  obtain ⟨a,ha⟩ := huv
  obtain ⟨b,hb⟩ := hvu
  have eq : b.val=a.val := (mem_singleton.mp b.property).trans (mem_singleton.mp a.property).symm
  rw [eq] at hb
  rcases e with ⟨j,i|p⟩
  · simp only [slabGraph,departure,arrival] at ha hb
    split at ha <;> split at hb <;> try contradiction
    have h := congrArg (fun u : Slab m I => u.1.val)
      (Option.some.inj (ha.trans hb.symm))
    dsimp at h
    omega
  · simp only [slabGraph,arrival] at ha hb
    split at ha <;> split at hb <;> try contradiction
    exact loopless p.val p.property
      (congrArg Prod.snd (Option.some.inj (ha.trans hb.symm)))

def Local (l : List I) (G : Graph (Slab m I) (Links m E))
    (Y : List (Config I) → ℝ) :=
  ∃ g : Slab m I → Config (Slab m I) → ℝ,
    (∀ v, outside v (g v)) ∧ (∀ v x, |g v x| ≤ 1) ∧
      ∀ x, |Y (word x) - ∑ t, ∑ i, residualSite G (t,i) (g (t,i)) x| ≤ rank l plus

theorem fixed_length (t q : ℝ) (ht : 0<t) (lt : t<1) (hq : 0<q)
    (loopless : ∀ p ∈ E, p.1≠p.2) (all : ∀ i, i∈l)
    {z : ℝ} (hz : 0≤z) (n k m : ℕ) (Y : List (Config I) → ℝ)
    (localY : Local l (slabGraph t q ht lt hq E m) Y) :
    |∑ w ∈ (pack plus (words n l) (k+1)).filter (fun w => w.length=m+1),
       law (T t q E) z w * Y w| ≤
    ∑ w ∈ (pack plus (words n l) (k+1)).filter (fun w => w.length=m+1),
       law (T t q E) z w * value l w := by
  obtain ⟨g,ext,bound,actual⟩ := localY
  have h := all_layers all (separate_single t q ht lt hq loopless) g ext bound n (k+1)
  have len (x : Config (Slab m I)) : (word x).length=m+1 := by
    simp [Bridge151.word]
  let G := slabGraph t q ht lt hq E m
  let F := fun x => ∑ s, ∑ i, residualSite G (s,i) (g (s,i)) x
  let S := accepted l n (k+1) m
  have err : |∑ x ∈ S, W G x * Y (word x) - ∑ x ∈ S, W G x * F x| ≤
      ∑ x ∈ S, W G x * rank l plus := by
    rw [←sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum ?_
    intro x _
    have p : 0 ≤ W G x := prod_nonneg (fun e _ => (G.pos e _ _).le)
    rw [←mul_sub,abs_mul,abs_of_nonneg p]
    exact mul_le_mul_of_nonneg_left (actual x) p
  rw [selected_sum,selected_sum]
  simp only [Fold151Rank.law,len,←slab_weight t q ht lt hq,mul_assoc,←mul_sum,
    abs_mul,abs_of_nonneg (pow_nonneg hz (m+1))]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hz _)
  have tri := abs_add (∑ x ∈ S, W G x * Y (word x) - ∑ x ∈ S, W G x * F x)
    (∑ x ∈ S, W G x * F x)
  rw [sub_add_cancel] at tri
  refine tri.trans ((add_le_add err h).trans ?_)
  simp only [rank_sum,mul_add,sum_add_distrib]
  exact le_of_eq (add_comm _ _)

theorem rank_bound (t q : ℝ) (ht : 0<t) (lt : t<1) (hq : 0<q)
    (loopless : ∀ p ∈ E, p.1≠p.2) (all : ∀ i, i∈l)
    {z : ℝ} (hz : 0≤z) (n k : ℕ) (Y : List (Config I) → ℝ)
    (localY : ∀ m, k ≤ m → Local l (slabGraph t q ht lt hq E m) Y) :
    |total (T t q E) z n l (k+1) Y| ≤ total (T t q E) z n l (k+1) (value l) := by
  let N := (k+1)*n^l.length
  have len (w : List (Config I)) (hw : w ∈ pack plus (words n l) (k+1)) :
      1 ≤ w.length ∧ w.length ≤ N := by
    obtain ⟨a,b⟩ := pack_bound n l _ _ hw
    exact ⟨by omega,b⟩
  rw [total,total,by_length _ N _ len,by_length _ N
      (fun w => law (T t q E) z w * value l w) len]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum ?_
  intro m _
  by_cases p : k ≤ m
  · exact fixed_length t q ht lt hq loopless all hz n k m Y (localY m p)
  · have empty : (pack plus (words n l) (k+1)).filter (fun w => w.length=m+1) = ∅ := by
      apply eq_empty_of_forall_not_mem
      intro w hw
      obtain ⟨hw,e⟩ := mem_filter.mp hw
      have h := (pack_bound n l _ _ hw).1
      omega
    simp [empty]

theorem physical_bound {t q α z L : ℝ} {h : Config I → ℝ}
    (eig : IsingPair150.PositivePair t q E α h)
    (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (D : ℕ) (hd : ∀ i, degree E i ≤ D) (nd : l.Nodup)
    (loopless : ∀ p ∈ E, p.1≠p.2) (all : ∀ i, i∈l)
    (hz : 0<z) (root : Return150.test n l (T t q E) z = 1) (upper : α*z≤L)
    (k : ℕ) (Y : List (Config I) → ℝ)
    (localY : ∀ m, k ≤ m → Local l (slabGraph t q ht lt (zero_lt_one.trans_le hq) E m) Y) :
    |total (T t q E) z n l (k+1) Y| / total (T t q E) z n l (k+1) span ≤
      budget (Fold151Rank.factor q D) L := by
  have good := physical_kernel eig ht lt hq hc D hd nd
  have p := span_pos good.pos hz (Nat.zero_lt_succ k) root
  have a := rank_bound t q ht lt (zero_lt_one.trans_le hq) loopless all hz.le n k Y localY
  exact (div_le_div_of_nonneg_right a p.le).trans
    (physical_mean eig ht lt hq hc D hd nd (Nat.zero_lt_succ k) hz root upper)

end Physical

#print axioms site_zero
#print axioms safe_zero
#print axioms charged
#print axioms per_layer
#print axioms all_layers
#print axioms selected_sum
#print axioms rank_sum
#print axioms separate_single
#print axioms fixed_length
#print axioms rank_bound
#print axioms physical_bound
end Words151Rank
