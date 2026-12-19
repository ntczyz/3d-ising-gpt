/-
Independent proof of the periodic simple-cubic Ising pressure expansion.
Target: Audit228.exactSolution. See cubicZ, entry and item for its definitions.
Reproduces the integer series and error bound in Li, Li, Qi and Sun's
18 Dec 2026 manuscript. This file was assembled from the independent
project proofs in rounds 192 and 228. It contains no author Lean code.
Tested with Lean 4.8.0 and Mathlib v4.8.0. Run lake env lean IsingPressure.lean.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Polynomial

/- Shell228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset
variable {X : Type} [DecidableEq X]
variable (f : X→ℕ)

theorem hole (U : Finset X) : ∃r:ℕ,r≤U.card ∧ r∉U.image f := by
  by_contra h
  have h' : range (U.card+1)⊆U.image f := by
    intro i hi
    by_contra he
    exact h ⟨i,Nat.le_of_lt_succ (mem_range.mp hi),he⟩
  have g := (card_le_card h').trans card_image_le
  rw [card_range] at g
  exact Nat.not_succ_le_self _ g

def radius (U : Finset X) := Nat.find (hole f U)

theorem radiusBound (S T : Finset X) : radius f (S∪T)≤S.card+T.card :=
  (Nat.find_spec (hole f (S∪T))).1.trans (card_union_le S T)

theorem missing (U:Finset X) (x:X) (e:f x=radius f U) : x∉U :=
  fun h=>(Nat.find_spec (hole f U)).2 (mem_image.mpr ⟨x,h,e⟩)

def mix (r : ℕ) (S T:Finset X) := S.filter (fun x=> r≤f x) ∪ T.filter (fun x=>f x<r)

theorem memMix (r:ℕ) (S T:Finset X) (x:X) :
    x∈mix f r S T ↔ (x∈S ∧ r≤f x) ∨ (x∈T ∧ f x<r) := by
  simp only [mix,mem_union,mem_filter]

theorem unionMix (r:ℕ) (S T:Finset X) : mix f r S T ∪ mix f r T S=S∪T := by
  ext x
  rcases lt_or_ge (f x) r with h|h
  · simp [memMix,h,not_le.mpr h,or_comm]
  · simp [memMix,h,not_lt.mpr h]

theorem doubleMix (r:ℕ) (S T:Finset X) : mix f r (mix f r S T) (mix f r T S)=S := by
  ext x
  rcases lt_or_ge (f x) r with h|h
  · simp [memMix,h,not_le.mpr h]
  · simp [memMix,h,not_lt.mpr h]

theorem cardMix (r:ℕ) (S T:Finset X) :
    (mix f r S T).card+(mix f r T S).card=S.card+T.card := by
  have p : mix f r S T ∩ mix f r T S=S∩T := by
    ext x
    rcases lt_or_ge (f x) r with h|h
    · simp [memMix,h,not_le.mpr h,and_comm]
    · simp [memMix,h,not_lt.mpr h]
  rw [←card_union_add_card_inter,unionMix,p,card_union_add_card_inter]

theorem subsetMix (r:ℕ) (S T A:Finset X) (u:S⊆A) (v:∀x,f x<r→x∈A) : mix f r S T⊆A := by
  intro x hx
  rcases (memMix f r S T x).mp hx with h|h
  · exact u h.1
  · exact v x h.2

theorem memRoot (S T:Finset X) (x:X) (v:f x=0) :
    x∈mix f (radius f (S∪T)) S T ↔ x∈T := by
  by_cases h : f x=radius f (S∪T)
  · have u := missing f _ _ h
    simp only [mem_union,not_or] at u
    simp [memMix,u.1,u.2]
  · have a : f x<radius f (S∪T) := lt_of_le_of_ne (by rw [v]; exact Nat.zero_le _) h
    simp [memMix,a,not_le.mpr a]

def swapR (n:ℕ) (p:Finset X × Finset X) :=
  if p.1.card+p.2.card≤n then radius f (p.1∪p.2) else 0

def switch (n:ℕ) (p:Finset X × Finset X) :=
  (mix f (swapR f n p) p.1 p.2,mix f (swapR f n p) p.2 p.1)

theorem switchTwice (n:ℕ) (p:Finset X × Finset X) : switch f n (switch f n p)=p := by
  have h : swapR f n (switch f n p)=swapR f n p := by
    simp only [switch,swapR,cardMix,unionMix]
  rw [switch,h]
  simp only [switch,doubleMix,Prod.mk.eta]

theorem swapBound (n:ℕ) (p:Finset X × Finset X) : swapR f n p≤n := by
  unfold swapR
  split
  · exact (radiusBound f _ _).trans (by assumption)
  · exact Nat.zero_le _

theorem switchMem (n:ℕ) (A B:Finset X) (p:Finset X × Finset X)
    (a:∀x,f x<n→x∈A) (b:∀x,f x<n→x∈B) (hp:p∈A.powerset×ˢ B.powerset) :
    switch f n p∈A.powerset×ˢ B.powerset := by
  simp only [mem_product,mem_powerset] at hp ⊢
  exact ⟨subsetMix _ _ _ _ _ hp.1 (fun x h=>a x (h.trans_le (swapBound f n p))),
    subsetMix _ _ _ _ _ hp.2 (fun x h=>b x (h.trans_le (swapBound f n p)))⟩

#print axioms hole
#print axioms cardMix
#print axioms memRoot
#print axioms switchTwice
#print axioms switchMem

end Audit228
end
end

/- Edges228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset
variable {X D : Type} [DecidableEq X] [Fintype D] (f : X→ℕ)

def hit (A:Finset X) (U:X→D→X) (r:ℕ) (x:X) (d:D) := x∈A ∧ (f x<r ∨ f (U x d)<r)

def aligned (n:ℕ) (A B:Finset X) (U V:X→D→X) :=
  ∀r≤n,∀x d,hit f A U r x d→x∈B ∧ U x d=V x d ∧ f x≤r ∧ f (U x d)≤r

def edgeCost (S:Finset X) (x y:X) : ℕ := if (x∈S ↔ y∈S) then 0 else 1

def edgeMark (A:Finset X) (U:X→D→X) (S:Finset X) (x:X) (d:D) :=
  if x∈A then edgeCost S x (U x d) else 0

def energy (A:Finset X) (U:X→D→X) (S:Finset X) := ∑ x∈A,∑ d,edgeCost S x (U x d)

theorem switchInside (S T:Finset X) (x:X) (r:ℕ)
    (v:r=radius f (S∪T)) (h:f x≤r) : x∈mix f r S T ↔ x∈T := by
  rcases h.eq_or_lt with e|e
  · have u := missing f _ _ (e.trans v)
    simp only [mem_union,not_or] at u
    simp [memMix,u.1,u.2]
  · simp [memMix,e,not_le.mpr e]

theorem stay (A:Finset X) (U:X→D→X) (S T:Finset X) (r:ℕ) (x:X) (d:D)
    (h:¬hit f A U r x d) : edgeMark A U (mix f r S T) x d=edgeMark A U S x d := by
  by_cases k : x∈A
  · have a : ¬f x<r := fun hx=>h ⟨k,.inl hx⟩
    have b : ¬f (U x d)<r := fun hx=>h ⟨k,.inr hx⟩
    simp [edgeMark,edgeCost,memMix,a,b,le_of_not_gt a,le_of_not_gt b]
  · simp [edgeMark,k]

theorem costPair (n:ℕ) (A B:Finset X) (U V:X→D→X) (S T:Finset X) (x:X) (d:D) (r:ℕ)
    (ab:aligned f n A B U V) (ba:aligned f n B A V U) (l:r≤n) (e:r=radius f (S∪T)) :
    edgeMark A U (mix f r S T) x d+edgeMark B V (mix f r T S) x d=
      edgeMark A U S x d+edgeMark B V T x d := by
  by_cases g : hit f A U r x d ∨ hit f B V r x d
  · have h : x∈A ∧ x∈B ∧ U x d=V x d ∧ f x≤r ∧ f (U x d)≤r := by
      rcases g with ga|gb
      · exact ⟨ga.1,ab _ l _ _ ga⟩
      · obtain ⟨p,q,t,y⟩ := ba _ l _ _ gb
        exact ⟨p,gb.1,q.symm,t,by rw [←q];exact y⟩
    obtain ⟨a,b,q,t,y⟩ := h
    have e' : r=radius f (T∪S) := by rw [union_comm T S];exact e
    simp only [edgeMark,if_pos a,if_pos b,←q,edgeCost,switchInside f S T x r e t,
      switchInside f S T _ r e y,switchInside f T S x r e' t,switchInside f T S _ r e' y]
    exact add_comm _ _
  · rw [stay f A U S T r x d (not_or.mp g).1,stay f B V T S r x d (not_or.mp g).2]

theorem energyPad (A B:Finset X) (U:X→D→X) (S:Finset X) (h:A⊆B) :
    energy A U S=∑x∈B,∑d,edgeMark A U S x d := by
  symm
  rw [←sum_subset h (fun x _ hx=>by simp [edgeMark,hx])]
  exact sum_congr rfl (fun x hx=>by simp [edgeMark,hx])

theorem energyPair (n:ℕ) (A B:Finset X) (U V:X→D→X) (S T:Finset X)
    (ab:aligned f n A B U V) (ba:aligned f n B A V U) (h:S.card+T.card≤n) :
    let r:=radius f (S∪T)
    energy A U (mix f r S T)+energy B V (mix f r T S)=energy A U S+energy B V T := by
  let r:=radius f (S∪T)
  have l : r≤n := (radiusBound f S T).trans h
  have u : A⊆A∪B := subset_union_left A B
  have v : B⊆A∪B := subset_union_right A B
  dsimp only
  rw [energyPad A _ _ _ u,energyPad B _ _ _ v,energyPad A _ _ S u,energyPad B _ _ T v,
    ←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [←sum_add_distrib,←sum_add_distrib]
  exact sum_congr rfl (fun d _=>costPair f n A B U V S T x d r ab ba l rfl)

#print axioms switchInside
#print axioms costPair
#print axioms energyPair

end Audit228
end
end

/- Swap228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset
variable {X D : Type} [DecidableEq X] [Fintype D] (f : X→ℕ)

open Polynomial

def cell (q:ℂ) (A:Finset X) (U:X→D→X) (S:Finset X) : Polynomial ℂ :=
  C (q^energy A U S)*Polynomial.X^S.card
def bulk (q:ℂ) (A:Finset X) (U:X→D→X) : Polynomial ℂ := ∑ S∈A.powerset,cell q A U S
def pinned (q:ℂ) (A:Finset X) (U:X→D→X) (o:X) : Polynomial ℂ :=
  ∑ S∈A.powerset, if o∈S then cell q A U S else 0

theorem cellProduct (A B:Finset X) (U V:X→D→X) (q:ℂ) (n:ℕ) (S T:Finset X) :
    (cell q A U S*cell q B V T).coeff n=
      if n=S.card+T.card then q^(energy A U S+energy B V T) else 0 := by
  rw [cell,cell,mul_mul_mul_comm,←map_mul,←pow_add,←pow_add,coeff_C_mul_X_pow]

theorem sumPairsCoeff (p q : Finset X→Polynomial ℂ) (A B:Finset X) (n:ℕ) :
    ((∑S∈A.powerset,p S)*(∑T∈B.powerset,q T)).coeff n=
      ∑w∈A.powerset×ˢ B.powerset, (p w.1*q w.2).coeff n := by
  rw [sum_mul,finset_sum_coeff,sum_product]
  exact sum_congr rfl (fun i _=>by rw [mul_sum,finset_sum_coeff])

theorem occupiedCross (o:X) (q:ℂ) (n:ℕ) (A B:Finset X) (U V:X→D→X)
    (v:f o=0) (a:∀x,f x<n→x∈A) (b:∀x,f x<n→x∈B)
    (ab:aligned f n A B U V) (ba:aligned f n B A V U) :
    ((pinned q A U o)*(bulk q B V)).coeff n=((bulk q A U)*(pinned q B V o)).coeff n := by
  classical
  unfold pinned bulk
  rw [sumPairsCoeff,sumPairsCoeff]
  apply sum_bij' (fun p _=>switch f n p) (fun p _=>switch f n p)
    (fun p h=>switchMem f n A B p a b h) (fun p h=>switchMem f n A B p a b h)
    (fun p _=>switchTwice f n p) (fun p _=>switchTwice f n p)
  rintro ⟨S,T⟩ _
  simp only [switch,ite_mul,mul_ite,zero_mul,mul_zero,apply_ite (fun z:Polynomial ℂ=>z.coeff n),
    coeff_zero,cellProduct,cardMix]
  by_cases h : n=S.card+T.card
  · have u := memRoot f T S o v
    rw [union_comm T S] at u
    have l : S.card+T.card≤n := h.ge
    simp only [swapR,if_pos l,u,energyPair f n A B U V S T ab ba l]
  · simp only [if_neg h,ite_self]

#print axioms cellProduct
#print axioms occupiedCross

end Audit228
end
end

/- Grid228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

abbrev Point := Fin 3 → ℕ
abbrev Tor (L:ℕ) := Fin 3 → ZMod L
def center (m:ℕ) : Point := fun _=>m
def depth (m:ℕ) (x:Point) := univ.sup (fun i=>max (x i-m) (m-x i))

theorem depthLE (m:ℕ) (x:Point) (r:ℕ) :
    depth m x≤r ↔ ∀i,x i≤m+r ∧ m≤x i+r := by
  simp only [depth,Finset.sup_le_iff,mem_univ,true_implies]
  apply forall_congr'
  intro i
  omega

theorem depthCenter (m:ℕ) : depth m (center m)=0 := by
  apply Nat.eq_zero_of_le_zero
  rw [depthLE]
  exact fun i=>⟨le_rfl,le_rfl⟩

def rep (L:ℕ) (v:Tor L) : Point := fun i=>(v i).val

theorem repInj (L:ℕ) [NeZero L] : Function.Injective (rep L) := by
  intro v w e
  funext i
  exact ZMod.val_injective L (congrFun e i)

def cube (L:ℕ) [NeZero L] := univ.image (rep L)

theorem memCube (L:ℕ) [NeZero L] (x:Point) : x∈cube L ↔ ∀i,x i<L := by
  constructor
  · intro h
    obtain ⟨v,_,rfl⟩ := mem_image.mp h
    exact fun i=>ZMod.val_lt _
  · intro h
    refine mem_image.mpr ⟨fun i=>(x i:ZMod L),mem_univ _,?_⟩
    funext i
    exact ZMod.val_natCast_of_lt (h i)

def jump (L:ℕ) (x:Point) (d:Fin 3) : Point := fun i=>if i=d then (x i+1)%L else x i
def dir (L:ℕ) (d:Fin 3) : Tor L := fun i=>if i=d then 1 else 0

theorem repStep (L:ℕ) [NeZero L] (v:Tor L) (d:Fin 3) :
    rep L (v+dir L d)=jump L (rep L v) d := by
  funext i
  by_cases h : i=d
  · simp only [rep,Pi.add_apply,dir,if_pos h,jump]
    rw [←ZMod.val_natCast,Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val]
  · simp [rep,dir,h,jump]

theorem depthCube (L m:ℕ) [NeZero L] (h:2*m<L) (x:Point) (k:depth m x≤m) : x∈cube L := by
  apply (memCube L x).mpr
  intro i
  have p := ((depthLE m x m).mp k i).1
  omega

theorem periodicAligned (m L M:ℕ) [NeZero L] [NeZero M] (h:2*m<L) (g:2*m<M) :
    aligned (depth m) m (cube L) (cube M) (jump L) (jump M) := by
  intro r hr x d hx
  obtain ⟨a,b⟩ := hx
  have l := (memCube L x).mp a d
  have w : x d+1≤2*m ∧ depth m x≤r ∧ depth m (jump L x d)≤r := by
    rcases b with k|k
    · have e := (depthLE m x (r-1)).mp (by omega)
      have t := e d
      have p : x d+1<L := by omega
      refine ⟨by omega,k.le,(depthLE _ _ _).mpr ?_⟩
      intro i
      by_cases u : i=d
      · rw [u]
        simp only [jump,if_true,Nat.mod_eq_of_lt p]
        omega
      · have z := e i
        simp only [jump,if_neg u]
        omega
    · have e := (depthLE m (jump L x d) (r-1)).mp (by omega)
      have t := e d
      simp only [jump,if_true] at t
      have p : x d+1<L := by
        by_contra c
        have eq : x d+1=L := by omega
        rw [eq,Nat.mod_self] at t
        omega
      rw [Nat.mod_eq_of_lt p] at t
      refine ⟨by omega,(depthLE _ _ _).mpr ?_,k.le⟩
      intro i
      by_cases u : i=d
      · rw [u];omega
      · have z := e i
        simp only [jump,if_neg u] at z
        omega
  refine ⟨depthCube M m g x (w.2.1.trans hr),?_,w.2⟩
  funext i
  by_cases u : i=d
  · simp only [jump,u,if_true,Nat.mod_eq_of_lt (w.1.trans_lt h),
      Nat.mod_eq_of_lt (w.1.trans_lt g)]
  · simp only [jump,if_neg u]

#print axioms repStep
#print axioms periodicAligned

end Audit228
end
end

/- Fugacity228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Real Finset Filter
open scoped Topology
variable {I S : Type} [Fintype I] [Fintype S]

def den (w x : ℝ) := 1-w*x
def mom (z : I→ℝ) (n : ℕ) := (∑i,z i^n)/(Fintype.card I:ℝ)
def fug (u : ℝ) := (1-u)/(1+u)
def gas (k e : S→ℕ) (y t : ℝ) := ∑i,t^(k i)*y^(e i)

/-- The real polynomial factorization obtained by pairing Lee-Yang roots.
    This is an explicit hypothesis, not an axiom. -/
def fold (z : I→ℝ) (Q : ℝ→ℝ) : Prop :=
  ∀u, u∈Set.Icc (0:ℝ) 1 → (Q (fug u))^2*(1+u)^(2*Fintype.card I) =
    2^(2*Fintype.card I)*∏i,den (1-u^2) (z i)

def potential (z : I→ℝ) (u : ℝ) :=
  (∑i,log (den (1-u^2) (z i)))-2*(Fintype.card I:ℝ)*log (1+u)

theorem nonneg_den (x w : ℝ) (hx : x∈Set.Ico 0 1) (hw : w∈Set.Icc 0 1) :
    0<den w x := by
  exact sub_pos.mpr ((mul_le_of_le_one_left hx.1 hw.2).trans_lt hx.2)

theorem fugRange (u : ℝ) (a : u∈Set.Icc (0:ℝ) 1) : fug u∈Set.Icc (0:ℝ) 1 := by
  have g : 0<1+u := by linarith only [a.1]
  exact ⟨div_nonneg (sub_nonneg.mpr a.2) g.le,
    (div_le_one g).mpr (by linarith only [a.1])⟩

theorem fugAnti : AntitoneOn fug (Set.Icc 0 1) := by
  intro x hx y hy h
  rw [fug,fug,div_le_div_iff (by linarith only [hy.1]) (by linarith only [hx.1])]
  linarith only [h]

theorem gasMono (k e : S→ℕ) (y : ℝ) (h : 0≤y) : MonotoneOn (gas k e y) (Set.Icc 0 1) := by
  intro x hx z _ a
  exact sum_le_sum fun i _=>mul_le_mul_of_nonneg_right
    (pow_le_pow_left hx.1 a (k i)) (pow_nonneg h (e i))

theorem logFold (z : I→ℝ) (Q : ℝ→ℝ) (ez : ∀i,z i∈Set.Ico 0 1) (f : fold z Q)
    (pq : ∀t,t∈Set.Icc (0:ℝ) 1 → 0<Q t) (u : ℝ) (hu : u∈Set.Icc 0 1) :
    potential z u=2*log (Q (fug u))-2*Fintype.card I*log 2 := by
  have a : 0<1+u := by linarith only [hu.1]
  have b : 1-u^2∈Set.Icc (0:ℝ) 1 :=
    ⟨by nlinarith only [hu.1,hu.2],by linarith only [sq_nonneg u]⟩
  have v (i : I) (_ : i∈(univ : Finset I)) : 0<den (1-u^2) (z i) :=
    nonneg_den _ _ (ez i) b
  have h := congrArg log (f u hu)
  rw [log_mul (pow_ne_zero _ (pq _ (fugRange u hu)).ne') (pow_ne_zero _ a.ne'),
    log_mul (by positivity) (prod_pos v).ne',log_prod _ _ (fun i hi=>(v i hi).ne'),
    log_pow,log_pow,log_pow] at h
  push_cast at h
  unfold potential
  linarith only [h]

theorem antiFold (z : I→ℝ) (Q : ℝ→ℝ) (ez : ∀i,z i∈Set.Ico 0 1) (f : fold z Q)
    (pq : ∀t,t∈Set.Icc (0:ℝ) 1 → 0<Q t) (mono : MonotoneOn Q (Set.Icc 0 1)) :
    AntitoneOn (potential z) (Set.Icc 0 1) := by
  intro a ha b hb e
  rw [logFold z Q ez f pq b hb,logFold z Q ez f pq a ha]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left (log_le_log (pq _ (fugRange b hb))
    (mono (fugRange b hb) (fugRange a ha) (fugAnti ha hb e))) (by norm_num)) _

#print axioms gasMono
#print axioms logFold
#print axioms antiFold

end Audit228
end
end

/- Slope228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Real Finset Filter
open scoped Topology
variable {I S : Type} [Fintype I] [Fintype S]

theorem gasPos (k e : S→ℕ) (y : ℝ) (h : 0≤y) (unit : ∃s,k s=0 ∧ e s=0)
    (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) : 0<gas k e y t := by
  obtain ⟨i,a,b⟩ := unit
  apply sum_pos' (fun j _=>mul_nonneg (pow_nonneg ht.1 (k j)) (pow_nonneg h (e j)))
  exact ⟨i,mem_univ _,by simp [a,b]⟩

theorem wave (u : ℝ) (hu : u∈Set.Icc (0:ℝ) 1) : 1-u^2∈Set.Icc (0:ℝ) 1 :=
  ⟨by nlinarith only [hu.1,hu.2],by linarith only [sq_nonneg u]⟩

theorem antiDeriv (f : ℝ→ℝ) (d u : ℝ) (h : AntitoneOn f (Set.Icc 0 1))
    (a : 0<u) (b : u<1) (r : HasDerivAt f d u) : d≤0 := by
  apply le_of_tendsto r.tendsto_slope_zero_right
  filter_upwards [Ioo_mem_nhdsWithin_Ioi (show (0:ℝ)∈Set.Ico 0 (1-u) from
    ⟨le_rfl,sub_pos.mpr b⟩)] with t ht
  have p : f (u+t)≤f u := h ⟨a.le,b.le⟩ ⟨add_nonneg a.le ht.1.le,by linarith only [ht.2]⟩
    (le_add_of_nonneg_right ht.1.le)
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le) (sub_nonpos.mpr p)

theorem potDeriv (z : I→ℝ) (ez : ∀i,z i∈Set.Ico 0 1) (u : ℝ) (hu : u∈Set.Icc 0 1) :
    HasDerivAt (potential z)
      ((∑i,2*u*z i/den (1-u^2) (z i))-2*Fintype.card I/(1+u)) u := by
  have g := hasDerivAt_id' u
  have h : HasDerivAt (fun x=>∑i,log (den (1-x^2) (z i)))
      (∑i,2*u*z i/den (1-u^2) (z i)) u := by
    apply HasDerivAt.sum
    intro i _
    have v : HasDerivAt (fun x=>den (1-x^2) (z i)) (2*u*z i) u := by
      convert ((((g.pow 2).const_sub 1).mul_const (z i)).const_sub 1) using 1
      norm_num
    exact v.log (nonneg_den _ _ (ez i) (wave u hu)).ne'
  have v : 0<1+u := by linarith only [hu.1]
  have t := ((g.const_add 1).log v.ne').const_mul (2*(Fintype.card I:ℝ))
  simpa only [←mul_div_assoc,mul_one,potential] using h.sub t

theorem kernel (u x : ℝ) (p : 0<den (1-u^2) x) :
    (1-u^2)*(2*u*x/den (1-u^2) x) = 2*u*(1/den (1-u^2) x-1) := by
  field_simp [p.ne']
  unfold den
  ring

theorem spinBound (z : I→ℝ) (u : ℝ) (e : ∀i,z i∈Set.Ico 0 1)
    (g : AntitoneOn (potential z) (Set.Icc 0 1)) (a : 0<u) (b : u<1) :
    u*(∑i,1/den (1-u^2) (z i)) ≤ (Fintype.card I:ℝ) := by
  have h := antiDeriv _ _ _ g a b (potDeriv z e u ⟨a.le,b.le⟩)
  have w := wave u ⟨a.le,b.le⟩
  have v := mul_le_mul_of_nonneg_left (sub_nonpos.mp h) w.1
  have r (i : I) := kernel u _ (nonneg_den _ _ (e i) w)
  have s : (1-u^2)*(2*(Fintype.card I:ℝ)/(1+u))=2*(Fintype.card I:ℝ)*(1-u) := by
    field_simp [show 1+u≠0 by linarith only [a]]
    ring
  rw [s,mul_sum] at v
  simp only [r,←mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at v
  linarith only [v]

#print axioms gasPos
#print axioms potDeriv
#print axioms spinBound

end Audit228
end
end

/- Moment228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Real Finset Filter
open scoped Topology
variable {I S : Type} [Fintype I] [Fintype S]

theorem peak (n : ℕ) (x : ℝ) (a : 0≤x) (_b : x≤1) : x^n*(1+n*(1-x))≤1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    have u : 0≤x^n*((n:ℝ)+1)*(1-x)^2 := by positivity
    linarith only [ih,u]

theorem shortSum (n : ℕ) (x : ℝ) (a : 0≤x) (b : x≤1) :
    (n+1:ℝ) ≤ (1+n*(1-x))*(∑j∈range (n+1),x^j) := by
  have h : (n:ℝ)*x^(n+1)≤∑j∈range n,x^(j+1) := by
    have h' := sum_le_sum (s:=range n) (f:=fun _=>x^(n+1)) (g:=fun j=>x^(j+1))
      (fun i hi=>pow_le_pow_of_le_one a b (Nat.succ_le_succ (mem_range.mp hi).le))
    simpa only [sum_const,nsmul_eq_mul,card_range] using h'
  have r : (n:ℝ)*x^(n+1)+1≤∑j∈range (n+1),x^j := by
    rw [sum_range_succ',pow_zero]
    exact add_le_add_right h _
  rw [add_mul,one_mul,mul_assoc,mul_neg_geom_sum]
  linarith only [r]

theorem tune (n : ℕ) (h : 0<n) :
    let u := 1/√((n:ℝ)+1)
    0<u ∧ u<1 ∧ u^2*(n+1)=1 := by
  have k : 0<(n:ℝ) := by exact_mod_cast h
  have s : 1<√((n:ℝ)+1) := by
    simpa only [sqrt_one] using sqrt_lt_sqrt (zero_le_one : (0:ℝ)≤1)
      (show (1:ℝ)<(n:ℝ)+1 by linarith)
  refine ⟨by positivity,(div_lt_one (by positivity)).mpr s,?_⟩
  rw [div_pow,sq_sqrt (by positivity),one_pow]
  field_simp

theorem tuneDen (u x : ℝ) (n : ℕ) (e : u^2*((n:ℝ)+1)=1) :
    den (1-u^2) x=u^2*(1+n*(1-x)) := by
  unfold den
  linarith only [e,congrArg (fun t:ℝ=>t*x) e]

theorem compareWindow (n : ℕ) (x u : ℝ) (e : u^2*((n:ℝ)+1)=1)
    (h : 0<den (1-u^2) x) (hx : x∈Set.Icc 0 1) :
    1/den (1-u^2) x≤∑j∈range (n+1),x^j := by
  rw [div_le_iff h,tuneDen u x n e]
  have j := mul_le_mul_of_nonneg_left (shortSum n x hx.1 hx.2) (sq_nonneg u)
  rw [e] at j
  linarith only [j]

theorem momentBound [Nonempty I] (z : I→ℝ) (n : ℕ) (e : ∀i,z i∈Set.Ico 0 1)
    (a : AntitoneOn (potential z) (Set.Icc 0 1)) (l : 0<n) :
    0≤mom z n ∧ mom z n ≤ 1/√((n:ℝ)+1) := by
  let u := 1/√((n:ℝ)+1)
  obtain ⟨hu,lu,eq⟩ := tune n l
  have p : 0<(Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨div_nonneg (sum_nonneg (fun i _=>pow_nonneg (e i).1 n)) p.le, (div_le_iff p).mpr ?_⟩
  have f (i : I) : z i^n ≤ u*(u*(1/den (1-u^2) (z i))) := by
    rw [←mul_assoc,←sq,←mul_div_assoc,mul_one,le_div_iff
      (nonneg_den _ _ (e i) (wave _ ⟨hu.le,lu.le⟩)),tuneDen u _ n eq]
    have v := mul_le_mul_of_nonneg_left (peak n _ (e i).1 (e i).2.le) (sq_nonneg u)
    linarith only [v]
  have r := sum_le_sum (s:=univ) fun i _=>f i
  simp only [←mul_sum] at r
  exact r.trans (mul_le_mul_of_nonneg_left (spinBound z u e a hu lu) hu.le)

#print axioms peak
#print axioms shortSum
#print axioms compareWindow
#print axioms momentBound

end Audit228
end
end

/- Gap228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Real Finset Filter
open scoped Topology
variable {I S : Type} [Fintype I] [Fintype S]

def term (m : ℕ→ℝ) (w : ℝ) (k : ℕ) := m (k+1)*w^(k+1)/(2*((k:ℝ)+1))
def bounded (m : ℕ→ℝ) := ∀n : ℕ,0<n → 0≤m n ∧ m n≤1/√((n:ℝ)+1)

theorem termPos (m : ℕ→ℝ) (w : ℝ) (b : bounded m) (a : 0≤w) (k : ℕ) :
    0≤term m w k :=
  div_nonneg (mul_nonneg (b _ (Nat.succ_pos k)).1 (pow_nonneg a _)) (by positivity)

theorem gap (k : ℕ) (h : 0<k) :
    1/(2*((k:ℝ)+1)*√((k:ℝ)+2))≤1/√(k:ℝ)-1/√((k:ℝ)+1) := by
  have p : (0:ℝ)<k := by exact_mod_cast h
  let a := √(k:ℝ)
  let b := √((k:ℝ)+1)
  have ha : 0<a := sqrt_pos.mpr p
  have hb : 0<b := sqrt_pos.mpr (by positivity)
  have e : a^2=(k:ℝ) := sq_sqrt p.le
  have f : b^2=(k:ℝ)+1 := sq_sqrt (by positivity)
  have t : b≤√((k:ℝ)+2) := sqrt_le_sqrt (by linarith only)
  have v : 0≤(b-a)^2*(2*b+a) := by positivity
  have w : a≤2*((k:ℝ)+1)*(b-a) := by
    apply sub_nonneg.mp
    have c : b^2-a^2=1 := by rw [f,e]; ring
    rw [←f]
    calc
      _ = (b-a)^2*(2*b+a)+(b^2-a^2-1)*a := by ring
      _ ≥ 0 := by rw [c,sub_self,zero_mul,add_zero]; exact v
  calc
    _ ≤ 1/(2*((k:ℝ)+1)*b) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left t (by positivity))
    _ ≤ 1/a-1/b := by
      rw [div_sub_div _ _ ha.ne' hb.ne',div_le_div_iff (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right w hb.le]

theorem stepTerm (m : ℕ→ℝ) (w : ℝ) (b : bounded m) (a : w∈Set.Icc 0 1)
    (N k : ℕ) (l : 0<N) (h : N≤k) :
    term m w k ≤ w^(N+1)/√(k:ℝ)-w^(N+1)/√((k:ℝ)+1) := by
  have v := (b _ (Nat.succ_pos k)).2
  rw [Nat.cast_succ,add_assoc,one_add_one_eq_two] at v
  have q := mul_le_mul v (pow_le_pow_of_le_one a.1 a.2 (Nat.succ_le_succ h))
    (pow_nonneg a.1 _) (by positivity)
  have t := div_le_div_of_nonneg_right q (show 0≤2*((k:ℝ)+1) by positivity)
  have g := mul_le_mul_of_nonneg_left (gap k (l.trans_le h)) (pow_nonneg a.1 (N+1))
  refine t.trans ?_
  simp only [mul_sub,←mul_div_assoc,mul_one] at g
  rw [div_mul_eq_mul_div,one_mul,div_div]
  simpa only [mul_comm] using g

#print axioms gap
#print axioms stepTerm

end Audit228
end
end

/- Tail228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Real Finset Filter
open scoped Topology
variable {I S : Type} [Fintype I] [Fintype S]

def partialSum (m:ℕ→ℝ) (w:ℝ) (N:ℕ) := ∑ k∈range N,term m w k

theorem tailFinite (m : ℕ→ℝ) (w : ℝ) (b : bounded m) (a : w∈Set.Icc 0 1)
    (N M : ℕ) (l : 0<N) (h : N≤M) :
    0≤partialSum m w M-partialSum m w N ∧
    partialSum m w M-partialSum m w N ≤ w^(N+1)/√(N:ℝ)-w^(N+1)/√(M:ℝ) := by
  induction M,h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have g := stepTerm m w b a N k l hk
    have u : partialSum m w (k+1)=partialSum m w k+term m w k :=
      sum_range_succ _ _
    rw [u,Nat.cast_succ]
    exact ⟨by linarith only [ih.1,termPos m w b a.1 k],by linarith only [ih.2,g]⟩

theorem momentSeries (m : ℕ→ℝ) (w : ℝ) (b : bounded m) (a : w∈Set.Icc 0 1) :
    Summable (term m w) := by
  apply summable_of_sum_le (c:=partialSum m w 1 + w^(1+1)/√(1:ℝ)) (termPos m w b a.1)
  intro s
  let M := s.sup id+1
  have h : s⊆range M := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hi))
  have q := (tailFinite m w b a 1 M (by decide) (Nat.succ_pos _)).2
  rw [Nat.cast_one] at q
  have v := div_nonneg (pow_nonneg a.1 (1+1)) (sqrt_nonneg (M:ℝ))
  apply (sum_le_sum_of_subset_of_nonneg h (fun i _ _=>termPos m w b a.1 i)).trans
  change partialSum m w M ≤ _
  linarith only [q,v]

theorem tailEstimate (m : ℕ→ℝ) (w : ℝ) (b : bounded m) (a : w∈Set.Icc 0 1)
    (N : ℕ) (l : 0<N) :
    0≤(∑' k,term m w k)-partialSum m w N ∧
    (∑' k,term m w k)-partialSum m w N ≤ w^(N+1)/√(N:ℝ) := by
  have h := (momentSeries m w b a).hasSum.tendsto_sum_nat.sub_const (partialSum m w N)
  constructor
  · apply ge_of_tendsto h
    filter_upwards [eventually_ge_atTop N] with M hm
    exact (tailFinite m w b a N M l hm).1
  · apply le_of_tendsto h
    filter_upwards [eventually_ge_atTop N] with M hm
    exact (tailFinite m w b a N M l hm).2.trans
      (sub_le_self _ (div_nonneg (pow_nonneg a.1 _) (sqrt_nonneg _)))

#print axioms tailFinite
#print axioms momentSeries
#print axioms tailEstimate

end Audit228
end
end

/- Log228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Real Finset Filter
open scoped Topology
variable {I S : Type} [Fintype I] [Fintype S]

theorem finiteLog (z : I→ℝ) (e : ∀i,z i∈Set.Ico 0 1) (w : ℝ) (a : w∈Set.Icc 0 1) :
    HasSum (term (mom z) w) ((∑i,-log (den w (z i)))/(2*Fintype.card I)) := by
  have h (i : I) (_ : i∈(univ:Finset I)) :
      HasSum (fun k:ℕ=>(w*z i)^(k+1)/((k:ℝ)+1)) (-log (den w (z i))) := by
    apply hasSum_pow_div_log_of_abs_lt_one
    rw [abs_of_nonneg (mul_nonneg a.1 (e i).1)]
    exact (mul_le_of_le_one_left (e i).1 a.2).trans_lt (e i).2
  apply ((hasSum_sum h).div_const (2*(Fintype.card I:ℝ))).congr_fun
  intro k
  simp only [term,mom,mul_pow,←sum_div,←mul_sum]
  generalize (∑ i,z i^(k+1))=d
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem gasIdentity [Nonempty I] (z : I→ℝ) (e : ∀i,z i∈Set.Ico 0 1)
    (Q : ℝ→ℝ) (f : fold z Q) (p : ∀t,t∈Set.Icc (0:ℝ) 1 → 0<Q t)
    (u : ℝ) (a : u∈Set.Icc 0 1) :
    log (Q (fug u))/Fintype.card I=log 2-log (1+u)-∑' k,term (mom z) (1-u^2) k := by
  have g := logFold z Q e f p u a
  unfold potential at g
  have v : 0<(Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [(finiteLog z e _ (wave _ a)).tsum_eq,sum_neg_distrib]
  field_simp
  linarith only [congrArg (fun t:ℝ=>t*Fintype.card I) g]

#print axioms finiteLog
#print axioms gasIdentity

end Audit228
end
end

/- Limit228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Real Finset Filter
open scoped Topology
variable {I S : Type} [Fintype I] [Fintype S]

theorem stableBound (m : ℕ→ℝ) (M : ℕ→ℕ→ℝ) (b : ∀L,bounded (M L))
    (s : ∀n,∀ᶠ L in atTop,M L n=m n) : bounded m := by
  intro n hn
  obtain ⟨L,v⟩ := (s n).exists
  rw [←v]
  exact b L n hn

theorem squeezeMoments (m : ℕ→ℝ) (M : ℕ→ℕ→ℝ) (b : ∀L,bounded (M L))
    (s : ∀n,∀ᶠ L in atTop,M L n=m n) (w:ℝ) (h:w∈Set.Icc 0 1) :
    Tendsto (fun L=>∑' k,term (M L) w k) atTop (𝓝 (∑' k,term m w k)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have r : Tendsto (fun n:ℕ=>1/√(n:ℝ)) atTop (𝓝 0) := by
    simpa only [sqrt_div (zero_le_one : (0:ℝ)≤1),sqrt_one,sqrt_zero]
      using tendsto_one_div_atTop_nhds_zero_nat.sqrt
  obtain ⟨N,hn,v⟩ := ((eventually_gt_atTop (0:ℕ)).and (r.eventually (gt_mem_nhds hε))).exists
  have p : w^(N+1)/√(N:ℝ)<ε :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right
      (pow_le_one _ h.1 h.2) (sqrt_nonneg _)) v
  have a : ∀ᶠ L in atTop,∀k∈range N,M L (k+1)=m (k+1) :=
    (eventually_all_finset _).mpr (fun k _=>s (k+1))
  filter_upwards [a] with L g
  have d : partialSum (M L) w N=partialSum m w N := by
    apply sum_congr rfl
    intro k hk
    rw [term,term,g k hk]
  obtain ⟨x,y⟩ := tailEstimate m w (stableBound m M b s) h N hn
  obtain ⟨x',y'⟩ := tailEstimate (M L) w (b L) h N hn
  rw [d] at x' y'
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith only [p,x',y],by linarith only [p,x,y']⟩

theorem gasLimit {A B : ℕ→Type} [∀L,Fintype (A L)] [∀L,Nonempty (A L)] [∀L,Fintype (B L)]
    (k e : ∀L,B L→ℕ) (y : ℝ) (z : ∀L,A L→ℝ) (m : ℕ→ℝ) (u : ℝ)
    (hy : 0≤y) (hu : u∈Set.Icc 0 1) (unit : ∀L,∃i,k L i=0 ∧ e L i=0)
    (ez : ∀L i,z L i∈Set.Ico 0 1) (f : ∀L,fold (z L) (gas (k L) (e L) y))
    (s : ∀n,∀ᶠ L in atTop,mom (z L) n=m n) :
    Tendsto (fun L=>log (gas (k L) (e L) y (fug u))/Fintype.card (A L))
      atTop (𝓝 (log 2-log (1+u)-∑' k,term m (1-u^2) k)) := by
  have g (L : ℕ) := gasPos (k L) (e L) y hy (unit L)
  have b (L : ℕ) : bounded (mom (z L)) :=
    fun n hn=>momentBound _ _ (ez L) (antiFold _ _ (ez L) (f L) (g L)
      (gasMono (k L) (e L) y hy)) hn
  have t := squeezeMoments m _ b s _ (wave _ hu)
  have j (L : ℕ) := gasIdentity _ (ez L) _ (f L) (g L) u hu
  simp_rw [j]
  exact tendsto_const_nhds.sub t

#print axioms stableBound
#print axioms squeezeMoments
#print axioms gasLimit

end Audit228
end
end

/- Projection228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Real Finset Filter
open scoped Topology
variable {I S : Type} [Fintype I] [Fintype S]

def axis (r : ℂ) := (1+r.re)/2

theorem axisRange (r : ℂ) (e : Complex.normSq r=1) (p : r≠1) : axis r∈Set.Ico 0 1 := by
  have t := Complex.normSq_pos.mpr (sub_ne_zero.mpr p)
  rw [Complex.normSq_apply] at e t
  simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im] at t
  constructor
  · unfold axis
    nlinarith only [e,sq_nonneg r.im,sq_nonneg (r.re+1)]
  · unfold axis
    linarith only [t,e]

theorem projected (u : ℝ) (hu : u∈Set.Icc 0 1) (r : ℂ) (g : Complex.normSq r=1) :
    Complex.normSq (↑(fug u)-r)*(1+u)^2=2^2*den (1-u^2) (axis r) := by
  have p : 0<1+u := by linarith only [hu.1]
  rw [Complex.normSq_sub,Complex.normSq_ofReal,g,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.conj_re,axis,den,fug]
  field_simp
  ring

theorem foldedRoots (r : I→ℂ) (Q : ℝ→ℝ) (p : ∀i,Complex.normSq (r i)=1)
    (eq : ∀t:ℝ,(Q t:ℂ)=∏i,(↑t-r i)) : fold (fun i=>axis (r i)) Q := by
  intro u hu
  have g := congrArg Complex.normSq (eq (fug u))
  rw [Complex.normSq_ofReal,map_prod] at g
  have f := prod_congr (s₁:=univ) (s₂:=univ) rfl (fun i _=>projected u hu (r i) (p i))
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,card_univ] at f
  rw [sq,g,pow_mul,pow_mul]
  exact f

#print axioms axisRange
#print axioms projected
#print axioms foldedRoots

end Audit228
end
end

/- Asano192.lean -/
section
/-! Multivariate Lee--Yang via a two-variable contraction. Use normSq
so all arguments, including the limit at the unit circle, are algebraic. -/
namespace Asano192
open Complex
noncomputable section
def inside (z : ℂ) := normSq z<1
def safe (a b c d : ℂ) :=
  ∀ x y : ℂ, inside x → inside y → a+b*x+c*y+d*x*y≠0

theorem affine (a b : ℂ) (h : ∀ x, inside x → a+b*x≠0) :
    normSq b ≤ normSq a := by
  by_contra! z
  have p := lt_of_le_of_lt (normSq_nonneg _) z
  have bn := normSq_pos.mp p
  have e : inside (-a/b) := by
    rw [inside,normSq_div,normSq_neg,div_lt_iff p,one_mul]
    exact z
  apply h _ e
  field_simp
  ring

theorem small (a b x : ℂ) (pa : a≠0) (le : normSq b ≤ normSq a)
    (hx : inside x) : a+b*x≠0 := by
  intro e
  have m := mul_lt_mul_of_pos_left hx (normSq_pos.mpr pa)
  have u := mul_le_mul_of_nonneg_right le (normSq_nonneg x)
  have g : a= -(b*x) := eq_neg_of_add_eq_zero_left e
  have k := congrArg normSq g
  rw [normSq_neg,normSq_mul] at k
  linarith only [m,u,k]

theorem both (a b : ℂ) (r : ℝ) :
    normSq (a+b*r)+normSq (a-b*r)=2*normSq a+2*(r*r)*normSq b := by
  rw [normSq_add,normSq_sub,normSq_mul,normSq_ofReal]
  ring

theorem slice (a b c d : ℂ) (h : safe a b c d)
    (r : ℝ) (u : r*r<1) :
    normSq c+r*r*normSq d ≤ normSq a+r*r*normSq b := by
  have k (x : ℂ) (hx : inside x) : normSq (c+d*x) ≤ normSq (a+b*x) := by
    apply affine
    intro y hy
    rw [add_mul,←add_assoc]
    exact h x y hx hy
  have g := k r (by rwa [inside,normSq_ofReal])
  have f := k (-r) (by rwa [inside,normSq_neg,normSq_ofReal])
  rw [mul_neg,mul_neg,←sub_eq_add_neg,←sub_eq_add_neg] at f
  linarith only [g,f,both a b r,both c d r]

theorem radial (a d : ℝ) (ha : 0≤a)
    (h : ∀ r : ℝ, r*r<1 → r*r*d ≤ a) : d≤a := by
  by_contra! k
  have p : 0<d := ha.trans_lt k
  let r := (a+d)/(2*d)
  have u : r<1 := by dsimp [r]; rw [div_lt_iff (by positivity : 0<2*d)]; linarith
  have v : 0≤r := by dsimp [r]; positivity
  have w := h r (by nlinarith)
  have g : r*(2*d)=a+d := div_mul_cancel₀ _ (by positivity)
  have f : 0<(d-a)^2 := pow_pos (by linarith) _
  have m := mul_le_mul_of_nonneg_right w p.le
  have n := congrArg (fun y : ℝ => y^2) g
  dsimp only at n
  linarith only [f,m,n]

theorem contract (a b c d : ℂ) (h : safe a b c d) (z : ℂ) (hz : inside z) :
    a+d*z≠0 := by
  have u : safe a c b d := by
    intro x y hx hy e
    apply h y x hy hx
    linear_combination e
  have e : normSq d≤normSq a := by
    apply radial _ _ (normSq_nonneg _)
    intro r hr
    have k := mul_nonneg (sub_nonneg.mpr hr.le)
      (add_nonneg (normSq_nonneg b) (normSq_nonneg c))
    linarith only [k,slice a b c d h r hr,slice a c b d u r hr]
  have zero : inside 0 := by norm_num [inside]
  have t := h 0 0 zero zero
  exact small _ _ _ (by simpa using t) e hz

theorem edge (q : ℝ) (h : 0≤q) (g : q≤1) : safe 1 q q 1 := by
  intro x y hx hy
  have p : (1:ℂ)+(q:ℂ)*x≠0 := by
    apply small _ _ _ one_ne_zero _ hx
    rw [normSq_ofReal,normSq_one]
    nlinarith
  have k : normSq ((q:ℂ)+x) ≤ normSq (1+(q:ℂ)*x) := by
    have m := mul_nonneg (show 0≤1-q*q by nlinarith) (sub_nonneg.mpr (le_of_lt hx))
    simp only [normSq_apply,add_re,add_im,one_re,one_im,ofReal_re,ofReal_im,mul_re,mul_im] at *
    linarith only [m]
  rw [one_mul,add_assoc _ ((q:ℂ)*y),←add_mul]
  exact small _ _ _ p k hy

#print axioms affine
#print axioms small
#print axioms slice
#print axioms radial
#print axioms contract
#print axioms edge
end
end Asano192
end

/- Insert192.lean -/
section
/-! Add a ferromagnetic bond to the two specified spin coordinates.
The two applications of contraction identify its two endpoint copies. -/
namespace Insert192
open Asano192
noncomputable section
theorem join (a b c d : ℂ) (h : safe a b c d) (q : ℝ) (p : 0≤q) (k : q≤1) :
    safe a (q*b) (q*c) d := by
  intro x y hx hy
  have first (v w : ℂ) (hv : inside v) (hw : inside w) :
      (a+c*v)*(1+q*w)+(b+d*v)*(q+w)*x ≠ 0 := by
    apply contract ((a+c*v)*(1+q*w)) ((b+d*v)*(1+q*w)) ((a+c*v)*(q+w))
      ((b+d*v)*(q+w)) _ x hx
    intro i j hi hj
    have h0 := mul_ne_zero (h i v hi hv) (edge q p k j w hj hw)
    intro e
    apply h0
    linear_combination e
  have g : safe (a+q*b*x) (c+q*d*x) (q*a+b*x) (q*c+d*x) := by
    intro v w hv hw e
    apply first v w hv hw
    linear_combination e
  intro e
  apply contract _ _ _ _ g y hy
  linear_combination e

#print axioms join
end
end Insert192
end

/- Circle192.lean -/
section
/-! A finite zero-free theorem for inhomogeneous ferromagnetic Ising
weights. S denotes the set of minus spins, z their site fugacities. -/
namespace Circle192
open Asano192 Finset
open scoped BigOperators
noncomputable section

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
def wire (S : Finset V) (u v : V) (w : ℂ) :=
  if (u∈S ↔ v∈S) then (1:ℂ) else w
def site (S : Finset V) (z : V → ℂ) := ∏ i ∈ S,z i
def set2 (z : V → ℂ) (u v : V) (x y : ℂ) : V → ℂ :=
  fun i => (if i=u ∨ i=v then 1 else z i)*(if i=u then x else 1)*(if i=v then y else 1)
def mute (z : V → ℂ) (u v : V) : V → ℂ := fun i => if i=u ∨ i=v then 1 else z i

theorem site2 (S : Finset V) (z : V → ℂ) (u v : V) (x y : ℂ) :
    site S (set2 z u v x y) =
     site S (mute z u v)*(if u∈S then x else 1)*(if v∈S then y else 1) := by
  simp only [site,set2,mute,prod_mul_distrib]
  simp

theorem original (z : V → ℂ) (u v : V) (h : u≠v) : set2 z u v (z u) (z v)=z := by
  funext i
  by_cases e : i=u
  · subst i; simp [set2,h]
  by_cases f : i=v
  · subst i; simp [set2,h.symm]
  simp [set2,e,f]

theorem inside2 {z : V → ℂ} (u v : V) (h : u≠v)
    (hz : ∀ i,inside (z i)) {x y : ℂ} (hx : inside x) (hy : inside y) :
    ∀ i,inside (set2 z u v x y i) := by
  intro i
  by_cases e : i=u
  · subst i; simpa [set2,h] using hx
  by_cases f : i=v
  · subst i; simpa [set2,h.symm] using hy
  simpa [set2,e,f] using hz i

variable (a b : E → V) (q : E → ℝ)
def wt (F : Finset E) (S : Finset V) :=
  ∏ i ∈ F, wire S (a i) (b i) (q i)
def Z (F : Finset E) (z : V → ℂ) :=
  ∑ S : Finset V, wt a b q F S * site S z
def part (F : Finset E) (z : V → ℂ) (u v : V) (l r : Bool) :=
  ∑ S : Finset V, if decide (u∈S)=l ∧ decide (v∈S)=r
    then wt a b q F S * site S (mute z u v) else 0

theorem sectors (F : Finset E) (z : V → ℂ) (u v : V) (x y w : ℂ) :
    (∑ S : Finset V, wire S u v w * wt a b q F S * site S (set2 z u v x y)) =
     part a b q F z u v false false + w*part a b q F z u v true false*x +
     w*part a b q F z u v false true*y + part a b q F z u v true true*x*y := by
  simp only [part,mul_sum,sum_mul,←sum_add_distrib]
  apply sum_congr rfl
  intro S _
  rw [site2]
  by_cases l : u∈S <;> by_cases r : v∈S <;> simp [wire,l,r] <;> ring

theorem before (F : Finset E) (z : V → ℂ) (u v : V) (x y : ℂ) :
    Z a b q F (set2 z u v x y) =
     part a b q F z u v false false + part a b q F z u v true false*x +
     part a b q F z u v false true*y + part a b q F z u v true true*x*y := by
  simpa [wire,Z] using sectors a b q F z u v x y 1

theorem after (F : Finset E) (z : V → ℂ) (i : E) (hi : i ∉ F) (h : a i≠b i) :
    let u := a i
    let v := b i
    Z a b q (insert i F) z =
     part a b q F z u v false false + q i*part a b q F z u v true false*z u +
     q i*part a b q F z u v false true*z v + part a b q F z u v true true*z u*z v := by
  have e := sectors a b q F z (a i) (b i) (z (a i)) (z (b i)) (q i)
  rw [original z _ _ h] at e
  simpa only [Z,wt,prod_insert hi] using e

theorem empty (z : V → ℂ) : Z a b q ∅ z = ∏ i, (z i+1) := by
  rw [prod_add]
  simp [Z,wt,site]

theorem ferromagnetic (F : Finset E) (simple : ∀ i∈F, a i≠b i)
    (p : ∀ i∈F, 0≤q i) (k : ∀ i∈F,q i≤1) :
    ∀ z : V → ℂ, (∀ i, inside (z i)) → Z a b q F z ≠ 0 := by
  induction F using Finset.induction_on with
  | empty =>
    intro z hz
    rw [empty]
    apply prod_ne_zero_iff.mpr
    intro i _
    have u := small 1 1 (z i) one_ne_zero le_rfl (hz i)
    simpa [add_comm] using u
  | @insert i F hi ih =>
    intro z hz
    have sub : F ⊆ insert i F := subset_insert _ _
    have u := ih (fun e he => simple e (sub he)) (fun e he => p e (sub he))
      (fun e he => k e (sub he))
    have m := mem_insert_self i F
    have h := simple i m
    let A := part a b q F z (a i) (b i)
    have g : safe (A false false) (A true false) (A false true) (A true true) := by
      intro x y hx hy
      have t := u _ (inside2 _ _ h hz hx hy)
      rw [before] at t
      exact t
    rw [after a b q F z i hi h]
    exact Insert192.join _ _ _ _ g (q i) (p i m) (k i m) _ _ (hz _) (hz _)

#print axioms site2
#print axioms original
#print axioms inside2
#print axioms sectors
#print axioms before
#print axioms after
#print axioms empty
#print axioms ferromagnetic
end
end Circle192
end

/- Yang192.lean -/
section
/-! Spin reversal and the Lee--Yang circle property of every finite graph. -/
namespace Yang192
open Circle192 Asano192 Finset
open scoped BigOperators
noncomputable section
variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
variable (a b : E → V) (q : E → ℝ) (F : Finset E)

def poly (z : ℂ) := Z a b q F (fun _ => z)

theorem flip (S : Finset V) : wt a b q F Sᶜ=wt a b q F S := by
  unfold wt
  apply prod_congr rfl
  intro i _
  simp only [wire,mem_compl,not_iff_not]

theorem spin (S : Finset V) (z : ℂ) (h : z≠0) :
    site Sᶜ (fun _ => z)=z^(Fintype.card V)*site S (fun _ => z⁻¹) := by
  simp only [site,prod_const,inv_pow]
  apply (eq_mul_inv_iff_mul_eq₀ (pow_ne_zero S.card h)).mpr
  rw [←pow_add,card_compl]
  rw [Nat.sub_add_cancel (card_le_univ S)]

theorem reverse (z : ℂ) (h : z≠0) :
    poly a b q F z=z^(Fintype.card V)*poly a b q F z⁻¹ := by
  let p : (Finset V) ≃ (Finset V) := ⟨fun S => Sᶜ,fun S => Sᶜ,
    fun _ => compl_compl _,fun _ => compl_compl _⟩
  unfold poly Z
  conv_lhs => rw [←Equiv.sum_comp p]
  rw [mul_sum]
  apply sum_congr rfl
  intro S _
  change wt _ _ _ _ Sᶜ * site Sᶜ _ = _
  rw [flip,spin _ _ h]
  ring

theorem unit (simple : ∀ i∈F,a i≠b i)
    (p : ∀ i∈F,0≤q i) (k : ∀ i∈F,q i≤1)
    (z : ℂ) (hz : poly a b q F z=0) : Complex.normSq z=1 := by
  have small : ∀ u : ℂ, inside u → poly a b q F u≠0 :=
    fun u hu => ferromagnetic a b q F simple p k _ (fun _ => hu)
  rcases lt_trichotomy (Complex.normSq z) 1 with h|h|h
  · exact (small z h hz).elim
  · exact h
  · have nz := Complex.normSq_pos.mp (lt_trans zero_lt_one h)
    have inv : inside z⁻¹ := by
      rw [inside,Complex.normSq_inv]
      rw [←one_div,div_lt_iff (lt_trans zero_lt_one h),one_mul]
      exact h
    rw [reverse a b q F z nz] at hz
    exact (mul_ne_zero (pow_ne_zero _ nz) (small _ inv) hz).elim

#print axioms flip
#print axioms spin
#print axioms reverse
#print axioms unit
end
end Yang192
end

/- Ising228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Real Finset Filter
open scoped Topology
variable {I S : Type} [Fintype I] [Fintype S]

open Circle192 Polynomial
variable {E : Type} [DecidableEq I] [DecidableEq E]
variable (a b : E→I) (F : Finset E)

def cutSize (S : Finset I) := (F.filter fun j=>¬(a j∈S ↔ b j∈S)).card

theorem wtPower (q : ℝ) (S : Finset I) :
    wt a b (fun _=>q) F S=(q:ℂ)^cutSize a b F S := by
  unfold wt cutSize
  rw [←prod_const,prod_filter]
  apply prod_congr rfl
  intro i _
  simp only [wire,ite_not]

theorem partitionEval (q t : ℝ) :
    (gas Finset.card (cutSize a b F) q t:ℂ)=Yang192.poly a b (fun _=>q) F t := by
  unfold gas Yang192.poly Z
  rw [Complex.ofReal_sum]
  apply sum_congr rfl
  intro S _
  rw [wtPower,site,prod_const,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_pow,mul_comm]

theorem spinEmpty : ∃S:Finset I,S.card=0 ∧ cutSize a b F S=0 := by
  exact ⟨∅,by simp [cutSize]⟩

def isingPoly (q:ℝ) : Polynomial ℂ :=
  ∑ S:Finset I, C ((q:ℂ)^cutSize a b F S)*X^S.card

theorem polyEval (q:ℝ) (t:ℂ) :
    (isingPoly a b F q).eval t=Yang192.poly a b (fun _=>q) F t := by
  unfold isingPoly Yang192.poly Z
  rw [eval_finset_sum]
  apply sum_congr rfl
  intro S _
  rw [eval_mul,eval_C,eval_pow,eval_X,wtPower,site,prod_const]

theorem polyTop (q:ℝ) :
    (isingPoly a b F q).Monic ∧ (isingPoly a b F q).natDegree=Fintype.card I := by
  have l : (isingPoly a b F q).natDegree≤Fintype.card I := by
    apply natDegree_sum_le_of_forall_le
    intro S _
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_X_pow]
    exact card_le_univ _
  have h : (isingPoly a b F q).coeff (Fintype.card I)=1 := by
    rw [isingPoly,finset_sum_coeff,sum_eq_single (univ:Finset I)]
    · simp [coeff_C_mul_X_pow,cutSize]
    · intro S _ ne
      rw [coeff_C_mul_X_pow,if_neg]
      exact fun h=>ne (eq_univ_of_card S h.symm)
    · simp
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ l h,
    natDegree_eq_of_le_of_coeff_ne_zero l (by rw [h]; exact one_ne_zero)⟩

#print axioms Yang192.unit
#print axioms partitionEval
#print axioms polyEval
#print axioms polyTop

end Audit228
end
end

/- Cubic228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

abbrev Bond (L:ℕ) := Tor L × Fin 3
def tailV (L:ℕ) (e:Bond L) : Tor L := e.1
def headV (L:ℕ) (e:Bond L) : Tor L := e.1+dir L e.2

variable (L:ℕ) [NeZero L]
theorem noLoops (h:1<L) : ∀e∈(univ:Finset (Bond L)),tailV L e≠headV L e := by
  intro e _ g
  have t : dir L e.2=0 := add_left_cancel (a:=e.1) (by simpa [headV,tailV] using g.symm)
  have s : (1:ZMod L)=0 := by simpa [dir] using congrFun t e.2
  have z := ZMod.val_natCast_of_lt h
  rw [Nat.cast_one,s,ZMod.val_zero] at z
  contradiction

def edges (S:Finset (Tor L)) := cutSize (tailV L) (headV L) univ S

theorem edgesSum (S:Finset (Tor L)) : edges L S=∑v,∑d,edgeCost S v (v+dir L d) := by
  simp only [edges,cutSize,card_filter,Fintype.sum_prod_type,edgeCost,tailV,headV,ite_not]

theorem repMem (S:Finset (Tor L)) (v:Tor L) : rep L v∈S.image (rep L) ↔ v∈S := by
  constructor
  · intro p
    obtain ⟨w,h,e⟩ := mem_image.mp p
    exact (repInj L e) ▸ h
  · exact mem_image_of_mem _

theorem repEdges (S:Finset (Tor L)) :
    energy (cube L) (jump L) (S.image (rep L))=edges L S := by
  rw [edgesSum,energy,cube,sum_image (fun _ _ _ _ e=>repInj L e)]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro d _
  simp only [edgeCost,←repStep,repMem]

theorem sumReps (p:Finset Point → Polynomial ℂ) :
    ∑S∈(cube L).powerset,p S = ∑S:Finset (Tor L),p (S.image (rep L)) := by
  symm
  apply sum_bij (fun S _=> S.image (rep L))
  · intro S _
    exact mem_powerset.mpr (image_subset_image (subset_univ S))
  · exact fun _ _ _ _ e=>image_injective (repInj L) e
  · intro T h
    refine ⟨univ.filter (fun x=>rep L x∈T),mem_univ _,?_⟩
    ext x
    constructor
    · intro u
      obtain ⟨w,hw,rfl⟩ := mem_image.mp u
      exact (mem_filter.mp hw).2
    · intro hx
      obtain ⟨w,hw,rfl⟩ := mem_image.mp (mem_powerset.mp h hx)
      exact mem_image.mpr ⟨w,mem_filter.mpr ⟨hw,hx⟩,rfl⟩
  · exact fun _ _=>rfl

def torPoly (q:ℝ) := isingPoly (tailV L) (headV L) univ q
def torTerm (q:ℝ) (S:Finset (Tor L)) : Polynomial ℂ := C ((q:ℂ)^edges L S)*X^S.card
def torPin (q:ℝ) (v:Tor L) : Polynomial ℂ :=
  ∑S:Finset (Tor L),if v∈S then torTerm L q S else 0

theorem repCell (q:ℝ) (S:Finset (Tor L)) :
    cell q (cube L) (jump L) (S.image (rep L))=torTerm L q S := by
  rw [cell,repEdges,card_image_of_injective _ (repInj L),torTerm]

theorem torBulk (q:ℝ) : bulk (q:ℂ) (cube L) (jump L) = torPoly L q := by
  rw [bulk,sumReps]
  exact sum_congr rfl (fun S _=>repCell L q S)

theorem torPinned (q:ℝ) (v:Tor L) :
    pinned (q:ℂ) (cube L) (jump L) (rep L v) = torPin L q v := by
  rw [pinned,sumReps]
  simp only [repMem,repCell,torPin]

theorem unitCoeff (q:ℝ) : (torPoly L q).coeff 0=1 := by
  rw [torPoly,isingPoly,finset_sum_coeff,sum_eq_single (∅:Finset (Tor L))]
  · simp [coeff_C_mul_X_pow,cutSize]
  · intro S _ h
    rw [coeff_C_mul_X_pow,if_neg]
    exact fun e=>h (card_eq_zero.mp e.symm)
  · simp

#print axioms noLoops
#print axioms repEdges
#print axioms torBulk
#print axioms torPinned
#print axioms unitCoeff

end Audit228
end
end

/- Flat228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

variable (L:ℕ) [NeZero L]
theorem translateEdges (S:Finset (Tor L)) (z:Tor L) :
    edges L ((Equiv.addRight z).finsetCongr S)=edges L S := by
  rw [edgesSum,edgesSum,←Equiv.sum_comp (Equiv.addRight z) (fun v=>∑d,
    edgeCost ((Equiv.addRight z).finsetCongr S) v (v+dir L d))]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro d _
  have h : (Equiv.addRight z) v+dir L d=(Equiv.addRight z) (v+dir L d) :=
    add_right_comm v z _
  simp only [h,edgeCost,Equiv.finsetCongr_apply,mem_map_equiv,Equiv.symm_apply_apply]

theorem pinFlat (q:ℝ) (v w:Tor L) : torPin L q v=torPin L q w := by
  let z := w-v
  have h : (Equiv.addRight z) v=w := by change v+(w-v)=w; rw [add_comm,sub_add_cancel]
  rw [torPin,torPin,←Equiv.sum_comp (Equiv.addRight z).finsetCongr
    (fun S=>if w∈S then torTerm L q S else 0)]
  apply sum_congr rfl
  intro S _
  have g : w∈(Equiv.addRight z).finsetCongr S ↔ v∈S := by
    rw [Equiv.finsetCongr_apply,mem_map_equiv,←h,Equiv.symm_apply_apply]
  have b : ((Equiv.addRight z).finsetCongr S).card=S.card := by rw [Equiv.finsetCongr_apply,card_map]
  simp only [g,torTerm,translateEdges,b]

theorem markMono (z:ℂ) (n:ℕ) : X*derivative (C z*X^n)=C (n:ℂ)*(C z*X^n) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_mul,derivative_C,zero_mul,zero_add,derivative_X_pow,Nat.add_sub_cancel]
    rw [pow_succ]
    ring

theorem pinDeriv (q:ℝ) (v:Tor L) :
    C (Fintype.card (Tor L):ℂ)*torPin L q v=X*derivative (torPoly L q) := by
  have g : C (Fintype.card (Tor L):ℂ)*torPin L q v=∑ w,torPin L q w := by
    calc
      _ = ∑ _w:Tor L,torPin L q v := by
        rw [sum_const,card_univ,nsmul_eq_mul,map_natCast]
      _ = _ := sum_congr rfl (fun w _=>pinFlat L q v w)
  rw [g]
  have e : torPoly L q = ∑S:Finset (Tor L),torTerm L q S := rfl
  simp only [torPin,e,derivative_sum,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,torTerm,markMono,map_natCast]

theorem pinCross (M n:ℕ) [NeZero M] (h:2*n<L) (g:2*n<M) (q:ℝ) :
    (torPin L q 0*torPoly M q).coeff n=(torPoly L q*torPin M q 0).coeff n := by
  have e := occupiedCross (depth n) (center n) q n (cube L) (cube M) (jump L) (jump M)
    (depthCenter n) (fun x k=>depthCube L n h x k.le) (fun x k=>depthCube M n g x k.le)
    (periodicAligned n L M h g) (periodicAligned n M L g h)
  obtain ⟨v,_,a⟩ := mem_image.mp (depthCube L n h _ (le_of_eq (depthCenter n) |>.trans (Nat.zero_le _)))
  obtain ⟨w,_,b⟩ := mem_image.mp (depthCube M n g _ (le_of_eq (depthCenter n) |>.trans (Nat.zero_le _)))
  rw [torBulk,torBulk,←a,torPinned,a,←b,torPinned,pinFlat L q v 0,pinFlat M q w 0] at e
  exact e

#print axioms translateEdges
#print axioms pinFlat
#print axioms pinDeriv
#print axioms pinCross

end Audit228
end
end

/- Half228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

variable (L:ℕ) [NeZero L]
theorem cutEqual (S:Finset (Tor L)) : ∃e:ℕ,edges L S+2*e=6*S.card := by
  let b (v:Tor L) (d:Fin 3) : ℕ := if v∈S ∧ v+dir L d∈S then 1 else 0
  let s (v:Tor L) : ℕ := if v∈S then 1 else 0
  have a (v:Tor L) (d:Fin 3) :
      edgeCost S v (v+dir L d)+2*b v d=s v+s (v+dir L d) := by
    by_cases h : v∈S <;> by_cases k : v+dir L d∈S <;> simp [edgeCost,b,s,h,k]
  have j : ∑v,s v=S.card := by
    simp only [s,sum_boole,filter_univ_mem,Nat.cast_id]
  have e (d:Fin 3) : ∑v,s (v+dir L d)=S.card :=
    (Equiv.sum_comp (Equiv.addRight (dir L d)) s).trans j
  refine ⟨∑v,∑d,b v d,?_⟩
  rw [edgesSum,mul_sum,←sum_add_distrib]
  simp only [mul_sum,←sum_add_distrib,a]
  rw [sum_comm]
  have l (d:Fin 3) : (∑v,(s v+s (v+dir L d)))=S.card+S.card := by
    rw [sum_add_distrib,j,e]
  simp only [l,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  omega

theorem cutHalf (S:Finset (Tor L)) :
    2*(edges L S/2)=edges L S ∧ edges L S/2≤3*S.card := by
  obtain ⟨j,h⟩ := cutEqual L S
  omega

def pieces (p:Finset (Tor L)→Prop) [DecidablePred p] (k:ℕ) : Polynomial ℤ :=
  ∑ S:Finset (Tor L), if p S ∧ k=S.card then X^(edges L S/2) else 0
def zQ (k:ℕ) := pieces L (fun _=>True) k
def zH (k:ℕ) := pieces L (fun S=>0∈S) k

def zStep : ℕ→ℕ→Polynomial ℤ
  | 0=>fun k=>zH L (k+1)
  | m+1=>fun k=>zStep m (k+1)-zStep m 0*zQ L (k+1)

theorem piecesDegree (p:Finset (Tor L)→Prop) [DecidablePred p] (k:ℕ) :
    (pieces L p k).natDegree≤3*k := by
  apply natDegree_sum_le_of_forall_le
  intro S _
  split
  · rename_i h
    rw [natDegree_X_pow,h.2]
    exact (cutHalf L S).2
  · simp

theorem zStepDegree (m k:ℕ) : (zStep L m k).natDegree≤3*(m+k+1) := by
  induction m generalizing k with
  | zero =>
    simp only [zStep,zero_add]
    exact piecesDegree _ _ _
  | succ m ih =>
    simp only [zStep]
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · have h := ih (k+1)
      omega
    · apply natDegree_mul_le.trans
      have a := ih 0
      have w : (zQ L (k+1)).natDegree≤3*(k+1) := piecesDegree _ _ _
      omega

#print axioms cutEqual
#print axioms cutHalf
#print axioms zStepDegree

end Audit228
end
end

/- Newton228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem derCross (L M n:ℕ) [NeZero L] [NeZero M] (h:2*(n+1)<L) (g:2*(n+1)<M) (q:ℝ) :
    ((derivative (torPoly L q))*torPoly M q).coeff n/(Fintype.card (Tor L):ℂ)=
    ((derivative (torPoly M q))*torPoly L q).coeff n/(Fintype.card (Tor M):ℂ) := by
  have l : (Fintype.card (Tor L):ℂ)≠0 := by exact_mod_cast Fintype.card_pos.ne'
  have v : (Fintype.card (Tor M):ℂ)≠0 := by exact_mod_cast Fintype.card_pos.ne'
  rw [←coeff_X_mul,←coeff_X_mul (derivative (torPoly M q)*torPoly L q),
      ←mul_assoc,←mul_assoc,←pinDeriv L q 0,←pinDeriv M q 0,
      mul_assoc,mul_assoc,coeff_C_mul,coeff_C_mul,pinCross L M (n+1) h g q,
      mul_comm (torPoly L q),mul_div_cancel_left₀ _ l,mul_div_cancel_left₀ _ v]

def cutRoot (r:I→ℂ) (Q:Polynomial ℂ) (i:I) := (∏j∈univ.erase i,(X-C (r j)))*Q

theorem withCut (r:I→ℂ) (P Q:Polynomial ℂ) (s:P=∏i,(X-C (r i))) (i:I) :
    P*Q=(X-C (r i))*cutRoot r Q i := by
  rw [s,cutRoot,←mul_assoc,mul_prod_erase _ (fun j=>X-C (r j)) (mem_univ i)]

theorem differentCuts (r:I→ℂ) (P Q:Polynomial ℂ) (s:P=∏i,(X-C (r i))) :
    derivative P*Q=∑i,cutRoot r Q i := by
  have v : derivative (∏i,(X-C (r i)))=∑i,∏j∈univ.erase i,(X-C (r j)) := by
    have w := derivative_prod (s:=(univ:Finset I).val) (f:=fun i=>X-C (r i))
    simp only [derivative_X_sub_C,mul_one] at w
    unfold Finset.prod Finset.sum
    simp only [erase_val]
    exact w
  rw [s,v,sum_mul]
  rfl

def negPower (r:I→ℂ) (m:ℕ) := (∑i,(r i)⁻¹^m)/(Fintype.card I:ℂ)

def weighted (r:I→ℂ) (Q:Polynomial ℂ) (m k:ℕ) :=
  (∑i,(r i)⁻¹^m*(cutRoot r Q i).coeff k)/(Fintype.card I:ℂ)

theorem markBase (r:I→ℂ) (P Q:Polynomial ℂ) (s:P=∏i,(X-C (r i))) (k:ℕ) :
    weighted r Q 0 k=(derivative P*Q).coeff k/(Fintype.card I:ℂ) := by
  simp only [weighted,pow_zero,one_mul,differentCuts r P Q s,finset_sum_coeff]

theorem markThread (r:I→ℂ) (P Q:Polynomial ℂ) (s:P=∏i,(X-C (r i)))
    (v:∀i,r i≠0) (m k:ℕ) :
    weighted r Q (m+1) k=weighted r Q m (k+1)+negPower r (m+1)*(P*Q).coeff (k+1) := by
  rw [weighted,weighted,negPower,div_mul_eq_mul_div,←add_div,sum_mul,←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [withCut r P Q s i,sub_mul,coeff_sub,coeff_X_mul,coeff_C_mul,pow_succ]
  field_simp [v i]
  ring

theorem markValue (r:I→ℂ) (P Q:Polynomial ℂ) (s:P=∏i,(X-C (r i)))
    (v:∀i,r i≠0) (m:ℕ) (h:(P*Q).coeff 0=1) :
    negPower r (m+1) = -weighted r Q m 0 := by
  rw [negPower,weighted,←neg_div,←sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [withCut r P Q s i,sub_mul,coeff_sub,coeff_X_mul_zero,coeff_C_mul] at h
  have t : (cutRoot r Q i).coeff 0 = -(r i)⁻¹ := by
    apply mul_left_cancel₀ (v i)
    rw [mul_neg,mul_inv_cancel (v i)]
    rw [←h]
    ring
  rw [t,pow_succ,mul_neg,neg_neg]

#print axioms derCross
#print axioms differentCuts
#print axioms markThread
#print axioms markValue

end Audit228
end
end

/- Induct228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem commonNewton [Nonempty I] [Nonempty J] (r:I→ℂ) (z:J→ℂ)
    (P Q:Polynomial ℂ) (s:P=∏i,(X-C (r i))) (t:Q=∏i,(X-C (z i)))
    (n:ℕ) (u:∀i,r i≠0) (v:∀i,z i≠0) (e:(P*Q).coeff 0=1)
    (l:∀k<n,(derivative P*Q).coeff k/(Fintype.card I:ℂ)=
      (derivative Q*P).coeff k/(Fintype.card J:ℂ)) :
    ∀m≤n,negPower r m=negPower z m := by
  have b : ∀m,∀k,m+k<n → weighted r Q m k=weighted z P m k := by
    intro m
    induction m with
    | zero =>
      intro k hk
      rw [markBase r P Q s,markBase z Q P t]
      exact l k (by omega)
    | succ m ih =>
      intro k hk
      have eq : negPower r (m+1)=negPower z (m+1) := by
        rw [markValue r P Q s u m e,markValue z Q P t v m (by rwa [mul_comm]),
          ih 0 (by omega)]
      rw [markThread r P Q s u,markThread z Q P t v,eq,mul_comm P Q,ih (k+1) (by omega)]
  intro m hm
  cases m with
  | zero =>
    have hi : (Fintype.card I:ℂ)≠0 := by exact_mod_cast Fintype.card_pos.ne'
    have hj : (Fintype.card J:ℂ)≠0 := by exact_mod_cast Fintype.card_pos.ne'
    simp only [negPower,pow_zero,sum_const,card_univ,nsmul_eq_mul,mul_one,div_self hi,div_self hj]
  | succ m =>
    rw [markValue r P Q s u m e,markValue z Q P t v m (by rwa [mul_comm]),b m 0 (by omega)]

theorem torNewton (L M n:ℕ) [NeZero L] [NeZero M] (h:2*n<L) (g:2*n<M) (q:ℝ)
    (r:Tor L→ℂ) (z:Tor M→ℂ) (s:torPoly L q=∏i,(X-C (r i)))
    (t:torPoly M q=∏i,(X-C (z i))) (u:∀i,Complex.normSq (r i)=1)
    (v:∀i,Complex.normSq (z i)=1) : ∀m≤n,negPower r m=negPower z m := by
  apply commonNewton r z _ _ s t n
    (fun i=>Complex.normSq_pos.mp (by rw [u];exact zero_lt_one))
    (fun i=>Complex.normSq_pos.mp (by rw [v];exact zero_lt_one))
  · rw [coeff_zero_eq_eval_zero,eval_mul,←coeff_zero_eq_eval_zero,←coeff_zero_eq_eval_zero,
      unitCoeff,unitCoeff,one_mul]
  · intro k hk
    exact derCross L M k (by omega) (by omega) q

#print axioms commonNewton
#print axioms torNewton

end Audit228
end
end

/- Finite228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

/-- Each row stores the residual numerator of H/(t P).
    Removing its constant term times P permits a one-place shift. -/
def stepQ (P H:Polynomial ℂ) : ℕ→ℕ→ℂ
  | 0 => fun k=>H.coeff (k+1)
  | m+1 => fun k=>stepQ P H m (k+1)-stepQ P H m 0*P.coeff (k+1)

variable (L:ℕ) [NeZero L] (q:ℝ)

def directPower : ℕ→ℝ
  | 0=>1
  | j+1=> -(stepQ (torPoly L q) (torPin L q 0) j 0).re

theorem stepCorrect (r:Tor L→ℂ) (e:torPoly L q=∏i,(X-C (r i)))
    (u:∀i,Complex.normSq (r i)=1) (m k:ℕ) :
    stepQ (torPoly L q) (torPin L q 0) m k=weighted r 1 m k := by
  have v (i : Tor L) : r i≠0 := Complex.normSq_pos.mp (by rw [u];exact zero_lt_one)
  induction m generalizing k with
  | zero =>
    have l : (Fintype.card (Tor L):ℂ)≠0 := by exact_mod_cast Fintype.card_pos.ne'
    rw [markBase _ _ _ e,mul_one,←coeff_X_mul,←pinDeriv L q 0,
      coeff_C_mul,mul_div_cancel_left₀ _ l,stepQ]
  | succ m ih =>
    simp only [stepQ,ih]
    rw [markThread _ _ _ e v,
      markValue _ _ _ e v m (by rw [mul_one,unitCoeff]),mul_one,neg_mul,sub_eq_add_neg]

theorem directCorrect (r:Tor L→ℂ) (e:torPoly L q=∏i,(X-C (r i)))
    (u:∀i,Complex.normSq (r i)=1) (m:ℕ) : directPower L q m=(negPower r m).re := by
  cases m with
  | zero =>
    have l : (Fintype.card (Tor L):ℂ)≠0 := by exact_mod_cast Fintype.card_pos.ne'
    simp only [directPower,negPower,pow_zero,sum_const,card_univ,nsmul_eq_mul,
      mul_one,div_self l,Complex.one_re]
  | succ j =>
    have v (i : Tor L) : r i≠0 := Complex.normSq_pos.mp (by rw [u];exact zero_lt_one)
    rw [markValue _ _ 1 e v j (by rw [mul_one,unitCoeff]),Complex.neg_re]
    simp only [directPower,stepCorrect L q r e u]

#print axioms stepCorrect
#print axioms directCorrect

end Audit228
end
end

/- Evaluate228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

def fromZ (y:ℝ) := eval₂RingHom (Int.castRingHom ℝ) y

theorem fromZX (y:ℝ) : fromZ y X=y := eval₂_X (Int.castRingHom ℝ) y
theorem fromZC (y:ℝ) (a:ℤ) : fromZ y (C a)=a := eval₂_C (Int.castRingHom ℝ) y

variable (L:ℕ) [NeZero L]
theorem evalPiece (q:ℝ) (k:ℕ) (S:Finset (Tor L)) :
    ↑(fromZ (q^2) (if k=S.card then X^(edges L S/2) else 0))=(torTerm L q S).coeff k := by
  rw [torTerm,coeff_C_mul_X_pow]
  by_cases h:k=S.card
  · rw [if_pos h,if_pos h,map_pow,fromZX,←pow_mul,(cutHalf L S).1,Complex.ofReal_pow]
  · rw [if_neg h,if_neg h,map_zero,Complex.ofReal_zero]

theorem evalZQ (q:ℝ) (k:ℕ) : ↑(fromZ (q^2) (zQ L k))=(torPoly L q).coeff k := by
  have h : torPoly L q=∑S:Finset (Tor L),torTerm L q S := rfl
  rw [h,finset_sum_coeff,zQ,pieces,map_sum,Complex.ofReal_sum]
  apply sum_congr rfl
  intro S _
  simp only [true_and]
  exact evalPiece L q k S

theorem evalZH (q:ℝ) (k:ℕ) : ↑(fromZ (q^2) (zH L k))=(torPin L q 0).coeff k := by
  rw [torPin,finset_sum_coeff,zH,pieces,map_sum,Complex.ofReal_sum]
  apply sum_congr rfl
  intro S _
  by_cases h : 0∈S
  · simp only [h,true_and,if_true]
    exact evalPiece L q k S
  · simp [h]

theorem zStepExact (q:ℝ) (m k:ℕ) :
    ↑(fromZ (q^2) (zStep L m k))=stepQ (torPoly L q) (torPin L q 0) m k := by
  induction m generalizing k with
  | zero => simp only [zStep,stepQ,evalZH]
  | succ m ih =>
    simp only [zStep,stepQ,map_sub,map_mul,Complex.ofReal_sub,Complex.ofReal_mul,ih,evalZQ]

#print axioms evalZQ
#print axioms evalZH
#print axioms zStepExact

end Audit228
end
end

/- Split228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem splitPoly (P:Polynomial ℂ) (h:P.Monic) (d:P.natDegree=Fintype.card I) :
    ∃r:I→ℂ,P=∏i,(X-C (r i)) := by
  have s := IsAlgClosed.splits P
  have l : Fintype.card I=P.roots.toList.length := by
    rw [Multiset.length_toList,splits_iff_card_roots.mp s,d]
  let e := Fintype.equivFinOfCardEq l
  let g := fun a:ℂ=>X-C a
  refine ⟨fun i=>P.roots.toList.get (e i),?_⟩
  calc
    _ = (P.roots.map g).prod := eq_prod_roots_of_monic_of_splits_id h s
    _ = (P.roots.toList.map g).prod := by
      rw [←Multiset.prod_coe,←Multiset.map_coe,Multiset.coe_toList]
    _ = _ := by
      rw [←Fin.prod_univ_get']
      exact (e.prod_comp (fun j=>g (P.roots.toList.get j))).symm

theorem rootOccurs (r:I→ℂ) (P:Polynomial ℂ) (e:P=∏i,(X-C (r i))) (i:I) :
    P.eval (r i)=0 := by
  rw [e,eval_prod]
  exact prod_eq_zero (mem_univ i) (by simp)

theorem torSplit (L:ℕ) [NeZero L] (q:ℝ) (p:0≤q) (g:q≤1) (h:1<L) :
    ∃r:Tor L→ℂ,(torPoly L q=∏i,(X-C (r i))) ∧ (∀i,Complex.normSq (r i)=1) ∧
    (∀i,axis (r i)∈Set.Ico 0 1) ∧ fold (fun i=>axis (r i)) (gas Finset.card (edges L) q) := by
  have t := polyTop (tailV L) (headV L) univ q
  obtain ⟨r,e⟩ := splitPoly _ t.1 t.2
  have a (i : Tor L) : Yang192.poly (tailV L) (headV L) (fun _=>q) univ (r i)=0 := by
    rw [←polyEval]
    exact rootOccurs r _ e i
  have b (i : Tor L) : Complex.normSq (r i)=1 :=
    Yang192.unit _ _ _ _ (noLoops L h) (fun _ _=>p) (fun _ _=>g) _ (a i)
  refine ⟨r,e,b,?_,?_⟩
  · intro i
    apply axisRange _ (b i)
    intro o
    have l := gasPos Finset.card _ q p (spinEmpty (tailV L) (headV L) univ) 1
      ⟨zero_le_one,le_refl _⟩
    have w := partitionEval (tailV L) (headV L) univ q 1
    rw [Complex.ofReal_one,←o,a,Complex.ofReal_eq_zero] at w
    exact l.ne' w
  · apply foldedRoots r _ b
    intro t
    rw [show edges L=cutSize (tailV L) (headV L) univ from rfl,partitionEval,←polyEval,e,eval_prod]
    simp

#print axioms splitPoly
#print axioms rootOccurs
#print axioms torSplit

end Audit228
end
end

/- Pair228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem axisSquare (z:ℂ) (h:Complex.normSq z=1) : ↑(4*axis z)=(z+1)^2*z⁻¹ := by
  have nz : z≠0 := Complex.normSq_pos.mp (by rw [h];exact zero_lt_one)
  rw [←div_eq_mul_inv,eq_div_iff nz]
  calc
    _ = (z+(starRingEnd ℂ) z+2)*z := by
      rw [Complex.add_conj,axis]
      push_cast
      ring
    _ = _ := by
      rw [add_mul,add_mul,mul_comm ((starRingEnd ℂ) z) z,Complex.mul_conj,h,Complex.ofReal_one]
      ring

theorem inverseMix (z:ℂ) (h:Complex.normSq z=1) (n k:ℕ) :
    (z^k*z⁻¹^n).re=(z⁻¹^(n-k+(k-n))).re := by
  have nz : z≠0 := Complex.normSq_pos.mp (by rw [h];exact zero_lt_one)
  rcases le_total k n with l|l
  · have a : z^k*z⁻¹^n=z⁻¹^(n-k) := by
      calc
        _ = z^k*(z⁻¹^k*z⁻¹^(n-k)) := by rw [pow_mul_pow_sub _ l]
        _ = _ := by rw [←mul_assoc,←mul_pow,mul_inv_cancel nz,one_pow,one_mul]
    rw [a,Nat.sub_eq_zero_of_le l,add_zero]
  · have a : z^k*z⁻¹^n=z^(k-n) := by
      calc
        _ = z^(k-n)*z^n*z⁻¹^n := by rw [←pow_add,Nat.sub_add_cancel l]
        _ = _ := by rw [mul_assoc,←mul_pow,mul_inv_cancel nz,one_pow,mul_one]
    rw [a,Nat.sub_eq_zero_of_le l,zero_add,Complex.inv_def,h,inv_one,
      Complex.ofReal_one,mul_one,←map_pow,Complex.conj_re]

theorem axisPow (z:ℂ) (h:Complex.normSq z=1) (n:ℕ) :
    4^n*axis z^n=∑ k∈range (2*n+1),((2*n).choose k:ℝ)*(z⁻¹^(n-k+(k-n))).re := by
  rw [←mul_pow,←Complex.ofReal_re ((4*axis z)^n),Complex.ofReal_pow,axisSquare z h,
      mul_pow,←pow_mul,add_pow,sum_mul,Complex.re_sum]
  apply sum_congr rfl
  intro k _
  rw [one_pow,mul_one,←inverseMix z h n k]
  rw [mul_right_comm,mul_comm (z^k*z⁻¹^n),←Complex.ofReal_natCast,Complex.re_ofReal_mul]

theorem pairedSum (n:ℕ) (g:ℕ→ℝ) :
    (∑ k∈range (2*n+1),((2*n).choose k:ℝ)*g (n-k+(k-n)))=
      ((2*n).choose n:ℝ)*g 0+2*∑j∈range n,((2*n).choose (n+j+1):ℝ)*g (j+1) := by
  let f := fun k:ℕ=>((2*n).choose k:ℝ)*g (n-k+(k-n))
  let a := ∑j∈range n,((2*n).choose (n+j+1):ℝ)*g (j+1)
  have lo : ∑k∈range n,f k=a := by
    rw [←sum_range_reflect]
    apply sum_congr rfl
    intro j hj
    have h := mem_range.mp hj
    dsimp only [f]
    rw [Nat.choose_symm_of_eq_add (n:=2*n) (a:=n-1-j) (b:=n+j+1) (by omega),
      show n-(n-1-j)+(n-1-j-n)=j+1 by omega]
  have hi : ∑k∈range n,f (n+(k+1))=a := by
    apply sum_congr rfl
    intro j _
    dsimp only [f]
    rw [←Nat.add_assoc,show n-(n+j+1)+(n+j+1-n)=j+1 by omega]
  have c : f n=((2*n).choose n:ℝ)*g 0 := by simp [f]
  change (∑k∈range (2*n+1),f k)=_+2*a
  rw [show 2*n+1=n+(n+1) by omega,sum_range_add,lo,sum_range_succ',hi,add_zero,c]
  ring

#print axioms axisSquare
#print axioms inverseMix
#print axioms axisPow
#print axioms pairedSum

end Audit228
end
end

/- Table228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def foldCoeff (n:ℕ) (g:ℕ→ℝ) :=
  (((2*n).choose n:ℝ)+2*∑j∈range n,((2*n).choose (n+j+1):ℝ)*g (j+1))/4^n

theorem momentNewton [Nonempty I] (r:I→ℂ) (u:∀i,Complex.normSq (r i)=1) (n:ℕ) :
    mom (fun i=>axis (r i)) n=foldCoeff n (fun j=>(negPower r j).re) := by
  have h : (negPower r 0).re=1 := by
    have l : (Fintype.card I:ℂ)≠0 := by exact_mod_cast Fintype.card_pos.ne'
    simp only [negPower,pow_zero,sum_const,card_univ,nsmul_eq_mul,mul_one,div_self l,Complex.one_re]
  have g := pairedSum n (fun j=>(negPower r j).re)
  rw [h,mul_one] at g
  rw [foldCoeff,eq_div_iff (by positivity),←g,mom,div_mul_eq_mul_div,
    mul_comm _ ((4:ℝ)^n),mul_sum]
  simp only [fun i=>axisPow _ (u i) n]
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro k _
  rw [←mul_sum,mul_div_assoc,negPower,←Complex.ofReal_natCast,Complex.div_ofReal_re,
    Complex.re_sum]

/-- A finite arithmetic definition at every order, using only plus/minus
    configurations and arithmetic. No zeros or infinite-volume data as input. -/
def table (q:ℝ) (n:ℕ) := foldCoeff n (directPower (2*n+3) q)

theorem stableTable (L:ℕ) [NeZero L] (q:ℝ) (h:0≤q) (k:q≤1) (r:Tor L→ℂ)
    (e:torPoly L q=∏i,(X-C (r i))) (u:∀i,Complex.normSq (r i)=1) (n:ℕ) (l:2*n<L) :
    mom (fun i=>axis (r i)) n=table q n := by
  obtain ⟨z,a,b,_,_⟩ := torSplit (2*n+3) q h k (by omega)
  have c := torNewton L (2*n+3) n l (by omega) q r z e a u b
  rw [momentNewton r u n,table,foldCoeff,foldCoeff]
  have g : ∀j∈range n,(negPower r (j+1)).re=directPower (2*n+3) q (j+1) := by
    intro j hj
    rw [directCorrect _ _ z a b,c (j+1) (mem_range.mp hj)]
  congr 3
  exact sum_congr rfl (fun j hj=>by rw [g j hj])

#print axioms momentNewton
#print axioms stableTable

end Audit228
end
end

/- Numerator228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

theorem centralDouble (n:ℕ) (h:0<n) : (2*n).choose n=2*(2*n-1).choose (n-1) := by
  cases n with
  | zero => omega
  | succ j =>
    have a : 2*(j+1)=2*j+1+1 := by omega
    rw [a,Nat.add_sub_cancel,Nat.add_sub_cancel,Nat.choose_succ_succ]
    rw [Nat.choose_symm_of_eq_add (n:=2*j+1) (a:=j+1) (b:=j) (by omega)]
    omega

def numerator (n:ℕ) : Polynomial ℤ :=
  C ((2*n-1).choose (n-1):ℤ) -
    ∑ j∈range n,C ((2*n).choose (n+j+1):ℤ)*zStep (2*n+3) j 0

theorem numeratorDegree (n:ℕ) : (numerator n).natDegree≤3*n := by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · rw [natDegree_C];exact Nat.zero_le _
  · apply natDegree_sum_le_of_forall_le
    intro j h
    apply (natDegree_C_mul_le _ _).trans
    have v := mem_range.mp h
    exact (zStepDegree _ _ _).trans (by omega)

theorem numeratorExact (q:ℝ) (n:ℕ) (h:0<n) : 2*fromZ (q^2) (numerator n)=4^n*table q n := by
  have a (j:ℕ) :
      directPower (2*n+3) q (j+1) = -fromZ (q^2) (zStep (2*n+3) j 0) := by
    simp only [directPower,←zStepExact,Complex.ofReal_re]
  rw [table,foldCoeff,←mul_div_assoc,mul_div_cancel_left₀ _ (show (4:ℝ)^n≠0 by positivity),centralDouble n h,
      numerator,map_sub,map_sum]
  simp only [map_mul,fromZC,a,mul_neg,sum_neg_distrib]
  push_cast
  ring

#print axioms centralDouble
#print axioms numeratorDegree
#print axioms numeratorExact

end Audit228
end
end

/- Vanish228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

open Real Filter
open scoped Topology

theorem zContinuous (P:Polynomial ℤ) : Continuous (fun x:ℝ=>fromZ x P) :=
  P.continuous_eval₂ (Int.castRingHom ℝ)

theorem dividesOne (P:Polynomial ℤ) (h:fromZ 1 P=0) : 1-X∣P := by
  have a := eval₂_at_apply (p:=P) (Int.castRingHom ℝ) 1
  rw [map_one] at a
  have b : (↑(P.eval 1):ℝ)=0 := Eq.trans a.symm h
  have e : (X-C (1:ℤ))∣P := dvd_iff_isRoot.mpr (show P.eval 1=0 by exact_mod_cast b)
  rw [map_one] at e
  rw [←neg_sub,neg_dvd]
  exact e

theorem dividesRate (B:ℝ→ℝ) (c:Continuous B) (n:ℕ) (P:Polynomial ℤ)
    (h:∀x∈Set.Ioo (0:ℝ) 1,|fromZ x P|≤(1-x)^n*B x) : (1-X)^n∣P := by
  induction n generalizing P with
  | zero => simp
  | succ n ih =>
    have a : Continuous (fun x:ℝ=> (1-x)^(n+1)*B x) :=
      ((continuous_const.sub continuous_id).pow _).mul c
    have b : ∀ᶠ x in 𝓝[<] (1:ℝ),|fromZ x P|≤(1-x)^(n+1)*B x := by
      filter_upwards [Ioo_mem_nhdsWithin_Iio (show (1:ℝ)∈Set.Ioc 0 1 from
        ⟨zero_lt_one,le_refl _⟩)] with x hx
      exact h x hx
    have t := le_of_tendsto_of_tendsto
      (tendsto_nhdsWithin_of_tendsto_nhds (zContinuous P).abs.continuousAt.tendsto)
      (tendsto_nhdsWithin_of_tendsto_nhds a.continuousAt.tendsto) b
    have j : |fromZ 1 P|≤(1-(1:ℝ))^(n+1)*B 1 := t
    simp only [sub_self,zero_pow (Nat.succ_ne_zero n),zero_mul] at j
    obtain ⟨Q,e⟩ := dividesOne P (abs_nonpos_iff.mp j)
    have q : (1-X)^n∣Q := by
      apply ih
      intro x hx
      have v := h x hx
      have k := sub_pos.mpr hx.2
      rw [e,map_mul,map_sub,map_one,fromZX,abs_mul,abs_of_pos k,pow_succ',mul_assoc] at v
      exact (mul_le_mul_left k).mp v
    rw [e,pow_succ']
    exact mul_dvd_mul_left _ q

#print axioms dividesOne
#print axioms dividesRate

end Audit228
end
end

/- Infinite228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

open Real Filter
open scoped Topology

theorem boundedTable (q:ℝ) (h:0≤q) (k:q≤1) : bounded (table q) := by
  intro n hn
  obtain ⟨r,e,u,ez,f⟩ := torSplit (2*n+3) q h k (by omega)
  rw [←stableTable _ q h k r e u n (by omega)]
  exact momentBound _ n ez (antiFold _ _ ez f
    (gasPos _ _ _ h (spinEmpty _ _ _)) (gasMono _ _ _ h)) hn

theorem cubicGas (q u:ℝ) (h:0≤q) (k:q≤1) (hu:u∈Set.Icc 0 1) :
    Tendsto (fun L:ℕ=>log (gas Finset.card (edges (L+3)) q (fug u))/Fintype.card (Tor (L+3)))
      atTop (𝓝 (log 2-log (1+u)-∑' j,term (table q) (1-u^2) j)) := by
  have p (L:ℕ) := torSplit (L+3) q h k (by omega)
  let r (L:ℕ) := (p L).choose
  have hp (L:ℕ) := (p L).choose_spec
  apply gasLimit (A:=fun L=>Tor (L+3)) (B:=fun L=>Finset (Tor (L+3)))
    (fun _=>Finset.card) (fun L=>edges (L+3)) q (fun L i=>axis (r L i)) (table q)
    u h hu (fun L=>spinEmpty _ _ _) (fun L=>(hp L).2.2.1) (fun L=>(hp L).2.2.2)
  intro n
  filter_upwards [eventually_ge_atTop (2*n)] with L l
  exact stableTable _ q h k (r L) (hp L).1 (hp L).2.1 n (by omega)

#print axioms boundedTable
#print axioms cubicGas

end Audit228
end
end

/- First228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

open Real Filter
open scoped Topology

theorem independentRoots (L:ℕ) [NeZero L] (t:ℂ) :
    (torPoly L 1).eval t=(t+1)^Fintype.card (Tor L) := by
  have a : Circle192.Z (tailV L) (headV L) (fun _=>1) univ (fun _=>t)=
      Circle192.Z (tailV L) (headV L) (fun _=>1) ∅ (fun _=>t) := by
    simp [Circle192.Z,Circle192.wt,Circle192.wire]
  rw [torPoly,polyEval,Yang192.poly,a,Circle192.empty,prod_const,card_univ]

theorem noFieldUnit (L:ℕ) [NeZero L] (r:Tor L→ℂ) (p:torPoly L 1=∏i,(X-C (r i))) :
    ∀i,axis (r i)=0 := by
  intro i
  have h := rootOccurs r _ p i
  rw [independentRoots] at h
  have t := eq_neg_of_add_eq_zero_left (pow_eq_zero h)
  rw [t]
  simp [axis]

theorem freePower (n:ℕ) (h:0<n) : table 1 n=0 := by
  obtain ⟨r,e,u,_,_⟩ := torSplit (2*n+3) 1 zero_le_one le_rfl (by omega)
  rw [←stableTable _ 1 zero_le_one le_rfl r e u n (by omega)]
  simp only [mom,noFieldUnit _ _ e,zero_pow h.ne',sum_const_zero,zero_div]

theorem numeratorVanish : fromZ 1 (numerator 1)=0 := by
  have h := numeratorExact 1 1 (by decide)
  rw [one_pow,freePower _ (by decide)] at h
  linarith only [h]

theorem momentAverage {I:Type} [Fintype I] [Nonempty I] (z:I→ℝ)
    (p:∀i,0≤z i) (n:ℕ) : mom z n≤((Fintype.card I:ℝ)*mom z 1)^n := by
  have h : 0<(Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  unfold mom
  rw [div_le_iff h,←mul_div_assoc,mul_div_cancel_left₀ _ h.ne']
  simp only [pow_one]
  have j := sum_le_sum (s:=univ) (fun i (_:i∈(univ:Finset I))=>
    pow_le_pow_left (p i) (single_le_sum (f:=z) (fun v _=>p v) (mem_univ i)) n)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm] at j
  exact j

theorem valueBound (n:ℕ) (h:0<n) (q:ℝ) (u:0≤q) (v:q≤1) :
    |fromZ (q^2) (numerator n)|≤
      (2*(Fintype.card (Tor (2*n+3)):ℝ)*fromZ (q^2) (numerator 1))^n := by
  obtain ⟨r,e,s,b,_⟩ := torSplit (2*n+3) q u v (by omega)
  have a := momentAverage (fun i=>axis (r i)) (fun i=>(b i).1) n
  rw [stableTable _ q u v r e s n (by omega),stableTable _ q u v r e s 1 (by omega)] at a
  have w := mul_le_mul_of_nonneg_left a (show (0:ℝ)≤4^n by positivity)
  have j := numeratorExact q 1 (by decide)
  rw [pow_one] at j
  rw [←numeratorExact q n h,←mul_pow,
    show (4:ℝ)*(↑(Fintype.card (Tor (2*n+3)))*table q 1)=
      2*(Fintype.card (Tor (2*n+3)):ℝ)*fromZ (q^2) (numerator 1) by
        linarith only [congrArg (fun x:ℝ=>x*(Fintype.card (Tor (2*n+3)):ℝ)) j]] at w
  have k := mul_nonneg (show (0:ℝ)≤4^n by positivity) ((boundedTable _ u v) n h).1
  rw [←numeratorExact q n h] at k
  rw [abs_of_nonneg (by linarith only [k])]
  linarith only [w,k]

#print axioms noFieldUnit
#print axioms numeratorVanish
#print axioms momentAverage
#print axioms valueBound

end Audit228
end
end

/- Pal228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

open Real Filter
open scoped Topology

theorem numeratorDiv (n:ℕ) (h:0<n) : (1-X)^n ∣ numerator n := by
  obtain ⟨Q,e⟩ := dividesOne _ numeratorVanish
  let a := 2*(Fintype.card (Tor (2*n+3)):ℝ)
  apply dividesRate (fun x=>(a*fromZ x Q)^n) ((continuous_const.mul (zContinuous Q)).pow n)
  intro x hx
  have u := valueBound n h (√x) (sqrt_nonneg x) (Real.sqrt_le_one.mpr hx.2.le)
  rw [sq_sqrt hx.1.le,e,map_mul,map_sub,map_one,fromZX,mul_left_comm] at u
  rw [←mul_pow]
  exact u

/-- Dividing by (X-1)^n is monic even for odd n. The prefactor restores the sign. -/
def pal (n:ℕ) : Polynomial ℤ :=
  (-1)^n*(numerator n /ₘ (X-1)^n)

theorem palEq (n:ℕ) (h:0<n) : numerator n=(1-X)^n*pal n := by
  have g : ((X-1)^n:Polynomial ℤ).Monic := by
    simpa only [map_one] using (monic_X_sub_C (1:ℤ)).pow n
  obtain ⟨R,v⟩ := numeratorDiv n h
  have d : (X-1)^n ∣ numerator n := by
    refine ⟨(-1)^n*R,?_⟩
    rw [←mul_assoc,←mul_pow,show (X-1)*(-1:Polynomial ℤ)=1-X by ring,v]
  have t := modByMonic_add_div (numerator n) g
  rw [(modByMonic_eq_zero_iff_dvd g).mpr d,zero_add] at t
  rw [pal,←mul_assoc,←mul_pow,show (1-X)*(-1:Polynomial ℤ)=X-1 by ring,t]

theorem palDegree (n:ℕ) (h:0<n) : (pal n).natDegree≤2*n := by
  by_cases z:pal n=0
  · simp [z]
  have a : (1-X:Polynomial ℤ)≠0 := by
    rw [←neg_sub,neg_ne_zero]
    simpa only [map_one] using X_sub_C_ne_zero (1:ℤ)
  have b : (1-X:Polynomial ℤ).natDegree=1 := by
    rw [←neg_sub,natDegree_neg]
    simpa only [map_one] using natDegree_X_sub_C (1:ℤ)
  have t := numeratorDegree n
  rw [palEq n h,natDegree_mul (pow_ne_zero n a) z,natDegree_pow,b] at t
  omega

theorem palPhysical (q:ℝ) (n:ℕ) (h:0<n) :
    table q n=2*((1-q^2)/4)^n*fromZ (q^2) (pal n) := by
  have t := numeratorExact q n h
  rw [palEq n h,map_mul,map_pow,map_sub,map_one,fromZX] at t
  rw [div_pow]
  field_simp
  linarith only [t]

theorem palNonneg (q:ℝ) (h:0≤q) (u:q<1) (n:ℕ) (l:0<n) : 0≤fromZ (q^2) (pal n) := by
  have t := ((boundedTable q h u.le) n l).1
  rw [palPhysical _ _ l] at t
  have a : 0<1-q^2 := by nlinarith only [h,u]
  exact nonneg_of_mul_nonneg_right t (by positivity)

#print axioms numeratorDiv
#print axioms palEq
#print axioms palDegree
#print axioms palPhysical
#print axioms palNonneg

end Audit228
end
end

/- Physical228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

open Real Filter
open scoped Topology

variable (L:ℕ) [NeZero L]

/-- S consists of the minus spins. Each site has three outgoing periodic bonds. -/
def cubicZ (K h:ℝ) :=
  ∑S:Finset (Tor L),exp (K*(3*(Fintype.card (Tor L):ℝ)-2*edges L S)
    +h*((Fintype.card (Tor L):ℝ)-2*S.card))

theorem torCount : Fintype.card (Tor L)=L^3 := by
  simp [Tor,Fintype.card_fun,ZMod.card]

theorem flipZ (K h:ℝ) : cubicZ L K (-h)=cubicZ L K h := by
  have a (S:Finset (Tor L)) : edges L (Sᶜ)=edges L S := by
    simp only [edges,cutSize,mem_compl,not_iff_not]
  unfold cubicZ
  apply sum_bij' (fun S _=>Sᶜ) (fun S _=>Sᶜ) (fun _ _=>mem_univ _) (fun _ _=>mem_univ _)
    (fun S _=>compl_compl S) (fun S _=>compl_compl S)
  intro S _
  rw [a,card_compl,Nat.cast_sub (card_le_univ _)]
  congr 1
  ring

theorem normalizedZ (K h:ℝ) :
    cubicZ L K h=exp ((3*K+|h|)*Fintype.card (Tor L))*
      gas Finset.card (edges L) (exp (-2*K)) (exp (-2*|h|)) := by
  have z : cubicZ L K h=cubicZ L K |h| := by
    rcases le_total 0 h with v|v
    · rw [abs_of_nonneg v]
    · rw [abs_of_nonpos v,flipZ]
  rw [z,cubicZ,gas,mul_sum]
  apply sum_congr rfl
  intro S _
  rw [←exp_nat_mul,←exp_nat_mul,←exp_add,←exp_add]
  congr 1
  ring

theorem realPressure (K h:ℝ) :
    log (cubicZ L K h)/Fintype.card (Tor L)=3*K+|h|+
      log (gas Finset.card (edges L) (exp (-2*K)) (exp (-2*|h|)))/Fintype.card (Tor L) := by
  have p : 0<gas Finset.card (edges L) (exp (-2*K)) (exp (-2*|h|)) :=
    gasPos _ _ _ (exp_pos _).le (spinEmpty _ _ _) _
      ⟨(exp_pos _).le,exp_le_one_iff.mpr (by linarith only [abs_nonneg h])⟩
  have hv : (0:ℝ)<Fintype.card (Tor L) := by exact_mod_cast Fintype.card_pos
  rw [normalizedZ,log_mul (exp_pos _).ne' p.ne',log_exp,add_div,mul_div_cancel_right₀ _ hv.ne']

#print axioms torCount
#print axioms flipZ
#print axioms normalizedZ
#print axioms realPressure

end Audit228
end
end

/- Coupling228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

open Real Filter
open scoped Topology

theorem tempRange (K:ℝ) (k:0≤K) : exp (-2*K)∈Set.Icc (0:ℝ) 1 :=
  ⟨(exp_pos _).le,exp_le_one_iff.mpr (by linarith only [k])⟩

theorem fugInv (t:ℝ) (h:t∈Set.Icc 0 1) : fug (fug t)=t := by
  have p : 0<1+t := by linarith only [h.1]
  have b : 0<1+fug t := by linarith only [(fugRange t h).1]
  rw [fug,div_eq_iff b.ne',fug]
  field_simp
  ring

theorem realChange (h:ℝ) :
    let u := fug (exp (-2* |h|))
    1-u^2=1/cosh h^2 ∧ |h| +(log 2-log (1+u))=log (2*cosh h) := by
  let t := exp (-2* |h|)
  have b : 0<1+t := by positivity
  have a : exp |h| *(1+t)=2*cosh h := by
    dsimp only [t]
    rw [mul_add,mul_one,←exp_add,←cosh_abs h,cosh_eq]
    rw [show |h| + -2* |h| = - |h| by ring]
    ring
  have j : exp |h| ^2*t=1 := by
    dsimp only [t]
    rw [sq,←exp_add,←exp_add,show |h| + |h| + -2* |h| =0 by ring,exp_zero]
  have c : cosh h=exp |h| *(1+t)/2 := by linarith only [a]
  have d : 1+fug t=2/(1+t) := by
    rw [fug]
    field_simp
    ring
  change 1-fug t^2=1/cosh h^2 ∧ |h| +(log 2-log (1+fug t))=log (2*cosh h)
  constructor
  · rw [fug,c,eq_div_iff (by positivity)]
    calc
      _ = exp |h| ^2*t := by field_simp;ring
      _ = _ := j
  · rw [d,←a,log_div (by norm_num) b.ne',log_mul (exp_pos _).ne' b.ne',log_exp]
    ring

theorem waveRange (h:ℝ) : 1/cosh h^2∈Set.Icc (0:ℝ) 1 := by
  rw [←(realChange h).1]
  exact wave _ (fugRange _ (tempRange _ (abs_nonneg h)))

#print axioms realChange
#print axioms waveRange
#print axioms fugInv

end Audit228
end
end

/- Pressure228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

open Real Filter
open scoped Topology

/-- Arithmetic series with finite lattice coefficients, in physical variables. -/
def pressure (K h:ℝ) :=
  3*K+log (2*cosh h)-∑' j,term (table (exp (-2*K))) (1/cosh h^2) j

def truncation (K h:ℝ) (N:ℕ) :=
  3*K+log (2*cosh h)-partialSum (table (exp (-2*K))) (1/cosh h^2) N

/-- L+3 runs through every allowed side of the periodic simple cubic lattice. -/
theorem pressureLimit (K h:ℝ) (k:0≤K) :
    Tendsto (fun L:ℕ=>log (cubicZ (L+3) K h)/((L:ℝ)+3)^3) atTop (𝓝 (pressure K h)) := by
  have u := tempRange K k
  have v := tempRange _ (abs_nonneg h)
  have a := (cubicGas _ _ u.1 u.2 (fugRange _ v)).const_add (3*K+|h|)
  have l (L:ℕ) : ((L:ℝ)+3)^3=(Fintype.card (Tor (L+3)):ℝ) := by
    rw [torCount]
    push_cast
    rfl
  have z := realChange h
  rw [fugInv _ v,z.1] at a
  simp_rw [l,realPressure]
  unfold pressure
  rw [←z.2]
  convert a using 2
  ring

theorem pressureSum (K h:ℝ) (k:0≤K) :
    Summable (fun n=>‖term (table (exp (-2*K))) (1/cosh h^2) n‖) := by
  have u := tempRange K k
  exact summable_norm_iff.mpr (momentSeries _ _ (boundedTable _ u.1 u.2) (waveRange h))

theorem pressureError (K h:ℝ) (k:0≤K) (N:ℕ) (n:0<N) :
    0≤truncation K h N-pressure K h ∧
    truncation K h N-pressure K h ≤ (1/cosh h^2)^(N+1)/√(N:ℝ) := by
  have u := tempRange K k
  unfold truncation pressure
  rw [sub_sub_sub_cancel_left]
  exact tailEstimate _ _ (boundedTable _ u.1 u.2) (waveRange h) N n

theorem zeroError (K:ℝ) (k:0≤K) (N:ℕ) (n:0<N) :
    0≤truncation K 0 N-pressure K 0 ∧ truncation K 0 N-pressure K 0 ≤ 1/√(N:ℝ) := by
  simpa only [cosh_zero,one_pow,div_one] using pressureError K 0 k N n

#check pressureLimit
#check pressureSum
#check pressureError
#check zeroError
#print axioms pressureLimit
#print axioms pressureSum
#print axioms pressureError
#print axioms zeroError

end Audit228
end
end

/- Exact228.lean -/
section
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

open Real Filter
open scoped Topology

/-- The integers of (4.42). The finite definitions use no zero-finding oracle. -/
def entry (n k:ℕ) : ℤ := (pal n).coeff k

theorem intSeries (y:ℝ) (n:ℕ) (h:0<n) :
    fromZ y (pal n) = ∑ k ∈ range (2*n+1),(entry n k:ℝ)*y^k := by
  have a := (pal n).as_sum_range' (2*n+1) (Nat.lt_succ_of_le (palDegree n h))
  conv => lhs; rw [a]
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  rw [←C_mul_X_pow_eq_monomial,map_mul,fromZC,map_pow,fromZX,entry]

/-- The summand at positive order n = j+1, written as in (6.1). -/
def item (K h:ℝ) (j:ℕ) :=
  (∑k∈range (2*(j+1)+1),(entry (j+1) k:ℝ)*(exp (-4*K))^k)*
    ((1-exp (-4*K))/(4*cosh h^2))^(j+1)/((j:ℝ)+1)

theorem itemEqual (K h:ℝ) (j:ℕ) :
    item K h j = term (table (exp (-2*K))) (1/cosh h^2) j := by
  have t : exp (-4*K)=(exp (-2*K))^2 := by
    rw [sq,←exp_add]
    congr 1
    ring
  have b : (1-exp (-4*K))/(4*cosh h^2) =
      ((1-exp (-4*K))/4)*(1/cosh h^2) := by ring
  rw [item,←intSeries _ _ (Nat.succ_pos j),b,mul_pow,t,term,palPhysical _ _ (Nat.succ_pos j)]
  simp only [Nat.succ_eq_add_one,div_eq_mul_inv,mul_inv]
  ring

/-- Periodic cubic Ising pressure. All coefficients are finite integer constructions.
    K is the reduced ferromagnetic coupling, h is the signed reduced uniform field. -/
theorem exactSolution (K h:ℝ) (hk:0≤K) :
    Tendsto (fun L:ℕ=>log (cubicZ (L+3) K h)/((L:ℝ)+3)^3) atTop
      (𝓝 (3*K+log (2*cosh h) - ∑' j,item K h j)) ∧
    Summable (fun j=>‖item K h j‖) ∧
    ∀N:ℕ,0<N→0≤(∑'j,item K h j)-(∑j∈range N,item K h j) ∧
      (∑'j,item K h j)-(∑j∈range N,item K h j)≤(1/cosh h^2)^(N+1)/√(N:ℝ) := by
  have a : item K h=term (table (exp (-2*K))) (1/cosh h^2) := funext (itemEqual K h)
  rw [a]
  refine ⟨pressureLimit K h hk,pressureSum K h hk,?_⟩
  have t := tempRange _ hk
  intro N n
  exact tailEstimate _ _ (boundedTable _ t.1 t.2) (waveRange h) N n

#check exactSolution
#print axioms intSeries
#print axioms itemEqual
#print axioms exactSolution

end Audit228
end
end
