import CubicSupport131

namespace FiberSize131
open Sparse57 (Point)
open Incident102 (Edge tip)
open CubicSupport131
open scoped BigOperators
noncomputable section
abbrev Pair := ℤ × ℤ
def axis (d : Fin 3) (p : Point) : ℤ := if d=0 then p.1 else if d=1 then p.2.1 else p.2.2
def face (d : Fin 3) (p : Point) : Pair :=
  if d=0 then (p.2.1,p.2.2) else if d=1 then (p.2.2,p.1) else (p.1,p.2.1)
def point (d : Fin 3) (n : ℤ) (q : Pair) : Point :=
  if d=0 then (n,q.1,q.2) else if d=1 then (q.2,n,q.1) else (q.1,q.2,n)
theorem ax (d : Fin 3) (n : ℤ) (q : Pair) : axis d (point d n q)=n := by fin_cases d <;> rfl
theorem fc (d : Fin 3) (n : ℤ) (q : Pair) : face d (point d n q)=q := by fin_cases d <;> rfl
theorem restores (d : Fin 3) (p : Point) : point d (axis d p) (face d p)=p := by fin_cases d <;> rfl
theorem after (d : Fin 3) (n : ℤ) (q : Pair) : tip (point d n q,d)=point d (n+1) q := by fin_cases d <;> rfl
def proj (s : Finset Point) (d : Fin 3) := s.image (face d)
def slice (s : Finset Point) (d : Fin 3) (q : Pair) := (s.filter (fun p => face d p=q)).image (axis d)
theorem mem_slice (s : Finset Point) (d : Fin 3) (q : Pair) (n : ℤ) :
    n∈slice s d q ↔ point d n q∈s := by
  constructor
  · intro h
    obtain ⟨a,hit,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨ha,rfl⟩ := Finset.mem_filter.mp hit
    simpa [restores] using ha
  · intro h
    exact Finset.mem_image.mpr ⟨point d n q,Finset.mem_filter.mpr ⟨h,fc _ _ _⟩,ax _ _ _⟩
theorem inhabited_slice (s : Finset Point) (d : Fin 3) (q : proj s d) : (slice s d q.val).Nonempty := by
  obtain ⟨p,hp,e⟩ := Finset.mem_image.mp q.property
  exact ⟨axis d p,Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,e⟩,rfl⟩⟩

def left (s : Finset Point) (d : Fin 3) (q : proj s d) := (slice s d q.val).min' (inhabited_slice s d q)
def right (s : Finset Point) (d : Fin 3) (q : proj s d) := (slice s d q.val).max' (inhabited_slice s d q)
theorem left_le (s : Finset Point) (d : Fin 3) (q : proj s d) : left s d q≤right s d q :=
  Finset.min'_le _ _ (Finset.max'_mem _ _)
def cross (s : Finset Point) (d : Fin 3) (q : proj s d) (high : Bool) : Edge :=
  (point d (if high then right s d q else left s d q-1) q.val,d)

theorem crosses (s : Finset Point) (d : Fin 3) (q : proj s d) (b : Bool) : cross s d q b∈boundary s := by
  rw [mem_boundary]
  cases b
  · simp only [cross,ite_false,Bool.false_eq_true,after,Int.sub_add_cancel]
    have yes := (mem_slice s d q _).mp (Finset.min'_mem _ (inhabited_slice s d q))
    intro eqn
    have bad := Finset.min'_le _ _ ((mem_slice s d q _).mpr (eqn.mpr yes))
    change left s d q≤left s d q-1 at bad
    omega
  · simp only [cross,ite_true,after]
    have yes := (mem_slice s d q _).mp (Finset.max'_mem _ (inhabited_slice s d q))
    intro eqn
    have bad := Finset.le_max' _ _ ((mem_slice s d q _).mpr (eqn.mp yes))
    change right s d q+1≤right s d q at bad
    omega

def chooseEdge (s : Finset Point) (h : Σ d : Fin 3,proj s d × Bool) : boundary s :=
  ⟨cross s h.1 h.2.1 h.2.2,crosses ..⟩
theorem crossed_inj (s : Finset Point) : Function.Injective (chooseEdge s) := by
  rintro ⟨d,q,b⟩ ⟨t,r,c⟩ h
  have e := congrArg Subtype.val h
  change cross s d q b=cross s t r c at e
  have dir : d=t := congrArg Prod.snd e
  subst t
  have pp := congrArg Prod.fst e
  change point d _ q.val=point d _ r.val at pp
  have eq := congrArg (face d) pp
  simp only [fc] at eq
  have same : q=r := Subtype.ext eq
  subst r
  have ab := congrArg (axis d) pp
  simp only [ax] at ab
  have lo := left_le s d q
  cases b <;> cases c <;> simp_all [cross]
  all_goals omega
theorem projections (s : Finset Point) : 2*(∑ d : Fin 3,(proj s d).card)≤per s := by
  have h := Fintype.card_le_of_injective _ (crossed_inj s)
  simpa [per,Fintype.card_sigma,Fintype.card_prod,Finset.mul_sum,Nat.mul_comm] using h
end
end FiberSize131
