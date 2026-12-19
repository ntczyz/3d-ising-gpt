import Swap228
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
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
