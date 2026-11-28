import RectDisk130
import GibbsMono105

namespace RectMono130
open scoped BigOperators
open RectGas130
open Incident102 (sign)
noncomputable section

def lower : Bond → C
  | .x i j k | .y i j k | .z i j k => (i,j,k)
def upper : Bond → C
  | .x i j k => (i+1,j,k)
  | .y i j k => (i,j+1,k)
  | .z i j k => (i,j,k+1)

def InBox (X Y Z : Nat) (q : C) := q.1≤X ∧ q.2.1≤Y ∧ q.2.2≤Z
def point (X Y Z : Nat) (q : C) : vertices X Y Z :=
  (⟨min q.1 X,by omega⟩,⟨min q.2.1 Y,by omega⟩,⟨min q.2.2 Z,by omega⟩)
theorem valid {X Y Z : Nat} {a : Bond} (ha : a∈sites X Y Z) :
    InBox X Y Z (lower a) ∧ InBox X Y Z (upper a) := by
  cases a <;> simp only [sites_x,sites_y,sites_z] at ha <;> simp [InBox,lower,upper] <;> omega
theorem at_point {X Y Z : Nat} (s : vertices X Y Z → Bool) (q : C) (hq : InBox X Y Z q) :
    extend s q.1 q.2.1 q.2.2=s (point X Y Z q) := by
  rcases q with ⟨i,j,k⟩
  rcases hq with ⟨hi,hj,hk⟩
  simp [extend,point,hi,hj,hk]

def spinAt (s : Nat → Nat → Nat → Bool) (q : C) := s q.1 q.2.1 q.2.2
theorem ends_eq (s : Nat → Nat → Nat → Bool) (e : Bond) :
    RectGas130.ends s e=(spinAt s (lower e),spinAt s (upper e)) := by cases e <;> rfl
theorem read_eq (s : Nat → Nat → Nat → Bool) (e : Bond) :
    read (Curl130.gradient s) e=xor (spinAt s (lower e)) (spinAt s (upper e)) := by cases e <;> rfl

def left (X Y Z : Nat) (a : Bond) := point X Y Z (lower a)
def right (X Y Z : Nat) (a : Bond) := point X Y Z (upper a)
theorem equal_sign (s t : Bool) : spinSign s*spinSign t=sign s*sign t := by
  cases s <;> cases t <;> norm_num [spinSign,sign]

theorem exp_bond (K : ℝ) (s t : Bool) :
    Real.exp (K*(sign s*sign t))=Real.exp K*(if xor s t then Real.exp (-2*K) else 1) := by
  cases s <;> cases t <;> simp [sign,←Real.exp_add] <;> congr 1 <;> ring

def wK (K : ℝ) (_ : Bond) := Real.exp (-2*K)
def scale (X Y Z : Nat) (K : ℝ) := (Real.exp K)^(sites X Y Z).card

theorem physical_weight (X Y Z : Nat) (K : ℝ) (s : vertices X Y Z → Bool) :
    Real.exp (K*∑ e∈sites X Y Z,sign (s (left X Y Z e))*sign (s (right X Y Z e))) =
      scale X Y Z K * spinWt X Y Z (wK K) s := by
  unfold spinWt occupied scale
  rw [Finset.mul_sum,Real.exp_sum,Finset.prod_filter]
  rw [←Finset.prod_const,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e he
  unfold left right
  rw [exp_bond,read_eq]
  simp only [spinAt,at_point s _ (valid he).1,at_point s _ (valid he).2,wK]

def freeCorr (X Y Z : Nat) (a : Bond) (w : ℝ) :=
  (∑ s : vertices X Y Z → Bool, observable X Y Z (fun _ => w) a s)/
  (∑ s : vertices X Y Z → Bool, spinWt X Y Z (fun _ => w) s)

theorem as_gibbs (X Y Z : Nat) (K : ℝ) (a : Bond) (ha : a∈sites X Y Z) :
    freeCorr X Y Z a (Real.exp (-2*K)) =
      GibbsMono105.corr (sites X Y Z) (left X Y Z) (right X Y Z) K
        (GraphSources105.ends (left X Y Z a) (right X Y Z a)) := by
  simp only [GibbsMono105.corr,GraphSources105.gibbs,GraphSources105.one_edge,physical_weight]
  simp only [GraphSources105.chi,pow_zero,Finset.prod_const_one,one_mul]
  have observable_id (s : vertices X Y Z → Bool) :
      observable X Y Z (wK K) a s=sign (s (left X Y Z a))*sign (s (right X Y Z a))*spinWt X Y Z (wK K) s := by
    simp [observable,ends_eq,spinAt,at_point s _ (valid ha).1,at_point s _ (valid ha).2,equal_sign,left,right]
  have local_id (s : vertices X Y Z → Bool) :
      sign (s (left X Y Z a))*sign (s (right X Y Z a))*(scale X Y Z K * spinWt X Y Z (wK K) s) =
        scale X Y Z K * observable X Y Z (wK K) a s := by rw [observable_id]; ring
  simp_rw [local_id]
  rw [←Finset.mul_sum,←Finset.mul_sum,mul_div_mul_left]
  · rfl
  · exact pow_ne_zero _ (Real.exp_pos K).ne'

def shift (a : Bond) : Bond :=
  match a with
  | .x i j k => .x (i+1) (j+1) (k+1)
  | .y i j k => .y (i+1) (j+1) (k+1)
  | .z i j k => .z (i+1) (j+1) (k+1)
def shiftEdge : Bond ↪ Bond := ⟨shift,by
  intro a b eqn
  cases a <;> cases b <;> simp_all [shift]⟩
def up (q : C) : C := (q.1+1,q.2.1+1,q.2.2+1)
theorem valid_shift {X Y Z : Nat} {a : Bond} (ha : a∈sites X Y Z) :
    shift a ∈sites (X+2) (Y+2) (Z+2) := by
  cases a <;> simp only [shift,sites_x,sites_y,sites_z] at * <;> omega
def liftFin (n : Nat) (x : Fin (n+1)) : Fin ((n+2)+1) := ⟨x.val+1,by omega⟩
def liftBox (X Y Z : Nat) : vertices X Y Z ↪ vertices (X+2) (Y+2) (Z+2) where
  toFun v := (liftFin X v.1,liftFin Y v.2.1,liftFin Z v.2.2)
  inj' x y eqn := by
    obtain ⟨a,b,c⟩ := x
    obtain ⟨i,j,k⟩ := y
    have h1 := congrArg (fun v : vertices (X+2) (Y+2) (Z+2) => v.1.val) eqn
    have h2 := congrArg (fun v : vertices (X+2) (Y+2) (Z+2) => v.2.1.val) eqn
    have h3 := congrArg (fun v : vertices (X+2) (Y+2) (Z+2) => v.2.2.val) eqn
    exact Prod.ext (Fin.ext (Nat.succ.inj h1)) (Prod.ext (Fin.ext (Nat.succ.inj h2)) (Fin.ext (Nat.succ.inj h3)))
theorem point_up {X Y Z : Nat} (q : C) (valid : InBox X Y Z q) :
    liftBox X Y Z (point X Y Z q)=point (X+2) (Y+2) (Z+2) (up q) := by
  obtain ⟨hi,hj,hk⟩ := valid
  simp [liftBox,liftFin,point,up,hi,hj,hk,
    show q.1+1≤X+2 by omega,show q.2.1+1≤Y+2 by omega,show q.2.2+1≤Z+2 by omega]
theorem up_left {X Y Z : Nat} {e : Bond} (he : e∈sites X Y Z) :
    liftBox X Y Z (left X Y Z e)=left (X+2) (Y+2) (Z+2) (shift e) := by
  rw [left,point_up _ (valid he).1]
  cases e <;> rfl
theorem up_right {X Y Z : Nat} {e : Bond} (he : e∈sites X Y Z) :
    liftBox X Y Z (right X Y Z e)=right (X+2) (Y+2) (Z+2) (shift e) := by
  rw [right,point_up _ (valid he).2]
  cases e <;> rfl

theorem rename {V I J : Type} [Fintype V] [DecidableEq V] [DecidableEq I] [DecidableEq J]
    (E : Finset I) (f : I ↪ J) (a b : J → V) (K : ℝ) (p : V → Nat) :
    GibbsMono105.corr (E.map f) a b K p=GibbsMono105.corr E (a ∘ f) (b ∘ f) K p := by
  simp [GibbsMono105.corr,GraphSources105.gibbs]

theorem nested (X Y Z : Nat) (a : Bond) (ha : a∈sites X Y Z) (K : ℝ) (hk : 0≤K) :
    freeCorr X Y Z a (Real.exp (-2*K)) ≤
      freeCorr (X+2) (Y+2) (Z+2) (shift a) (Real.exp (-2*K)) := by
  rw [as_gibbs _ _ _ K a ha,as_gibbs _ _ _ K _ (valid_shift ha)]
  let E := sites X Y Z
  let L := left (X+2) (Y+2) (Z+2)
  let R := right (X+2) (Y+2) (Z+2)
  have emb := GibbsMono105.corr_embed E (left X Y Z) (right X Y Z) (L ∘ shiftEdge) (R ∘ shiftEdge)
    (liftBox X Y Z) (fun _ he => up_left he) (fun _ he => up_right he) K (left X Y Z a) (right X Y Z a)
  rw [up_left ha,up_right ha,←rename] at emb
  have sub : E.map shiftEdge ⊆ sites (X+2) (Y+2) (Z+2) := by
    intro e he
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp he
    exact valid_shift hb
  exact emb.le.trans (GibbsMono105.monotone L R K hk _ sub)

-- A centered exhaustion of ℤ³, with the reference bond (0,0,0) → (1,0,0).
def dimX (l : Nat) := 2*l+1
def dim (l : Nat) := 2*l
def mark (l : Nat) := Bond.x l l l
theorem mark_valid (l : Nat) : mark l∈sites (dimX l) (dim l) (dim l) := by
  simp [mark,sites_x,dimX,dim]; omega
theorem growing (K : ℝ) (hk : 0≤K) :
    Monotone (fun l => freeCorr (dimX l) (dim l) (dim l) (mark l) (Real.exp (-2*K))) := by
  apply monotone_nat_of_le_succ
  intro l
  simpa [dim,dimX,mark,shift,Nat.mul_succ,Nat.add_assoc] using
    nested (dimX l) (dim l) (dim l) (mark l) (mark_valid l) K hk
theorem bounded (K : ℝ) (hk : 0≤K) (l : Nat) :
    0≤freeCorr (dimX l) (dim l) (dim l) (mark l) (Real.exp (-2*K)) ∧
      freeCorr (dimX l) (dim l) (dim l) (mark l) (Real.exp (-2*K))≤1 := by
  rw [as_gibbs _ _ _ K _ (mark_valid l)]
  exact GibbsMono105.bounds _ _ _ K hk _

def centerCorr (l : Nat) (w : ℝ) := freeCorr (dimX l) (dim l) (dim l) (mark l) w
def coupling (w : ℝ) := -Real.log w/2
theorem coupling_spec {w : ℝ} (hw : 0<w) (h1 : w≤1) :
    0≤coupling w ∧ Real.exp (-2*coupling w)=w := by
  unfold coupling
  have hl := Real.log_nonpos hw.le h1
  constructor
  · linarith
  · rw [show -2*(-Real.log w/2)=Real.log w by ring,Real.exp_log hw]
theorem center_mono {w : ℝ} (hw : 0<w) (h1 : w≤1) : Monotone (fun l => centerCorr l w) := by
  obtain ⟨hk,eq⟩ := coupling_spec hw h1
  simpa only [centerCorr,eq] using growing (coupling w) hk
theorem center_bounds {w : ℝ} (hw : 0<w) (h1 : w≤1) (l : Nat) :
    0≤centerCorr l w ∧ centerCorr l w≤1 := by
  obtain ⟨hk,eq⟩ := coupling_spec hw h1
  simpa only [centerCorr,eq] using bounded (coupling w) hk l
def centerLimit (w : ℝ) := ⨆ l,centerCorr l w
theorem center_tendsto {w : ℝ} (hw : 0<w) (h1 : w≤1) :
    Filter.Tendsto (fun l => centerCorr l w) Filter.atTop (nhds (centerLimit w)) :=
  tendsto_atTop_ciSup (center_mono hw h1) ⟨1,fun _ ⟨l,e⟩ => e ▸ (center_bounds hw h1 l).2⟩

end
end RectMono130
