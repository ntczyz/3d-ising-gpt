import CubicBranch130
import Pressure131
namespace InteriorBulk131
open RectMono130 RectGas130
open scoped BigOperators
noncomputable section

theorem placement {x y z a b c : ℕ} (f : Bond ↪ Bond)
    (j : vertices x y z ↪ vertices a b c)
    (legal : ∀ e∈sites x y z, f e∈sites a b c)
    (lhs : ∀ e∈sites x y z,j (left x y z e)=left a b c (f e))
    (rhs : ∀ e∈sites x y z,j (right x y z e)=right a b c (f e))
    (e : Bond) (he : e∈sites x y z) (w : ℝ) (hw : 0<w) (h1 : w≤1) :
    freeCorr x y z e w≤freeCorr a b c (f e) w := by
  obtain ⟨hk,align⟩ := coupling_spec hw h1
  rw [←align,as_gibbs _ _ _ _ e he,as_gibbs _ _ _ _ _ (legal e he)]
  have eqn := GibbsMono105.corr_embed (sites x y z) (left x y z) (right x y z)
    (left a b c ∘ f) (right a b c ∘ f) j lhs rhs (coupling w) (left x y z e) (right x y z e)
  rw [lhs e he,rhs e he,←rename] at eqn
  apply eqn.le.trans (GibbsMono105.monotone _ _ _ hk _ _)
  intro s hs
  obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hs
  exact legal e he

def move (i j k : ℕ) : Bond ↪ Bond where
  toFun
    | .x a b c => .x (i+a) (j+b) (k+c)
    | .y a b c => .y (i+a) (j+b) (k+c)
    | .z a b c => .z (i+a) (j+b) (k+c)
  inj' := by intro a b h; cases a <;> cases b <;> simp_all
def coord (i j k : ℕ) (q : C) : C := (i+q.1,j+q.2.1,k+q.2.2)
def push {x a : ℕ} (i : ℕ) (h : i+x≤a) (v : Fin (x+1)) : Fin (a+1) := ⟨i+v.val,by omega⟩
def shift {x y z a b c} (i j k : ℕ) (hi : i+x≤a) (hj : j+y≤b) (hk : k+z≤c) :
    vertices x y z ↪ vertices a b c where
  toFun v := (push i hi v.1,push j hj v.2.1,push k hk v.2.2)
  inj' v t h := by
    obtain ⟨v1,v2,v3⟩ := v
    obtain ⟨t1,t2,t3⟩ := t
    have h1 := congrArg (fun v : vertices a b c => v.1.val) h
    have h2 := congrArg (fun v : vertices a b c => v.2.1.val) h
    have h3 := congrArg (fun v : vertices a b c => v.2.2.val) h
    exact Prod.ext (Fin.ext (Nat.add_left_cancel h1)) (Prod.ext (Fin.ext (Nat.add_left_cancel h2)) (Fin.ext (Nat.add_left_cancel h3)))
theorem shift_pt {x y z a b c} {i j k : ℕ} (hi : i+x≤a) (hj : j+y≤b) (hk : k+z≤c)
    (q : C) (valid : InBox x y z q) :
      shift i j k hi hj hk (point x y z q)=point a b c (coord i j k q) := by
  rcases q with ⟨s,t,u⟩
  rcases valid with ⟨hs,ht,hu⟩
  change s≤x at hs; change t≤y at ht; change u≤z at hu
  simp [shift,push,point,coord,hs,ht,hu,
    show i+s≤a by omega,show j+t≤b by omega,show k+u≤c by omega]
theorem translate {x y z a b c} (i j k : ℕ) (hi : i+x≤a) (hj : j+y≤b) (hk : k+z≤c)
    (e : Bond) (he : e∈sites x y z) (w : ℝ) (hw : 0<w) (h1 : w≤1) :
    freeCorr x y z e w≤freeCorr a b c (move i j k e) w := by
  apply placement (move i j k) (shift i j k hi hj hk) _ _ _ e he w hw h1
  · intro f hf; cases f <;> simp only [move,Function.Embedding.coeFn_mk,sites_x,sites_y,sites_z] at * <;> omega
  · intro f hf
    rw [left,shift_pt _ _ _ _ (valid hf).1]; cases f <;> rfl
  · intro f hf
    rw [right,shift_pt _ _ _ _ (valid hf).2]; cases f <;> rfl

def rot : Bond ↪ Bond where
  toFun
    | .x i j k => .y k i j
    | .y i j k => .z k i j
    | .z i j k => .x k i j
  inj' := by intro a b h; cases a <;> cases b <;> simp_all
def rotate (l : ℕ) : vertices l l l ↪ vertices l l l where
  toFun v := (v.2.2,v.1,v.2.1)
  inj' := by
    rintro ⟨a,b,c⟩ ⟨i,j,k⟩ h
    exact Prod.ext (congrArg (fun v : vertices l l l => v.2.1) h)
      (Prod.ext (congrArg (fun v : vertices l l l => v.2.2) h) (congrArg (fun v : vertices l l l => v.1) h))
theorem cyc (l : ℕ) (e : Bond) (he : e∈sites l l l) (w : ℝ) (hw : 0<w) (h1 : w≤1) :
    freeCorr l l l e w=freeCorr l l l (rot e) w := by
  have ok (v : Bond) (h : v∈sites l l l) : rot v∈sites l l l := by
    cases v <;> simp only [rot,Function.Embedding.coeFn_mk,sites_x,sites_y,sites_z] at * <;> tauto
  have step (s : Bond) (hs : s∈sites l l l) : freeCorr l l l s w≤freeCorr l l l (rot s) w := by
    apply placement rot (rotate l) ok _ _ s hs w hw h1
    · intro f _; cases f <;> rfl
    · intro f _; cases f <;> rfl
  have reverse := (step (rot e) (ok e he)).trans (step (rot (rot e)) (ok _ (ok _ he)))
  have back : rot (rot (rot e))=e := by cases e <;> rfl
  rw [back] at reverse; exact le_antisymm (step e he) reverse

def margin (m l t : ℕ) := m≤t ∧ t+m+1≤l
def Interior (m l : ℕ) (e : Bond) := margin m l (lower e).1 ∧
  margin m l (lower e).2.1 ∧ margin m l (lower e).2.2

theorem inner_x {m l i j k : ℕ} (hi : margin m l i) (hj : margin m l j) (hk : margin m l k)
    (w : ℝ) (hw : 0<w) (h1 : w≤1) :
    centerCorr m w≤freeCorr l l l (.x i j k) w := by
  obtain ⟨ai,bi⟩:=hi; obtain ⟨aj,bj⟩:=hj; obtain ⟨ak,bk⟩:=hk
  have h:=translate (a:=l) (b:=l) (c:=l) (i-m) (j-m) (k-m) (x:=dimX m) (y:=dim m) (z:=dim m)
    (by unfold dimX; omega) (by unfold dim; omega) (by unfold dim; omega)
    (mark m) (mark_valid m) w hw h1
  simpa only [move,Function.Embedding.coeFn_mk,mark,Nat.sub_add_cancel ai,Nat.sub_add_cancel aj,Nat.sub_add_cancel ak,centerCorr] using h

theorem outer_x {l i j k : ℕ} (h : Bond.x i j k∈sites l l l)
    (w : ℝ) (hw : 0<w) (h1 : w≤1) :
    freeCorr l l l (.x i j k) w≤centerLimit w := by
  obtain ⟨ai,aj,ak⟩:=(sites_x _ _ _ _ _ _).mp h
  have ins:=translate (a:=dimX l) (b:=dim l) (c:=dim l) (l-i) (l-j) (l-k) (x:=l) (y:=l) (z:=l)
    (by unfold dimX; omega) (by unfold dim; omega) (by unfold dim; omega)
    (.x i j k) h w hw h1
  have eq : move (l-i) (l-j) (l-k) (.x i j k)=mark l := by
    simp [move,mark,Nat.sub_add_cancel ai.le,Nat.sub_add_cancel aj,Nat.sub_add_cancel ak]
  rw [eq] at ins
  exact ins.trans (le_ciSup (f:=fun l => centerCorr l w)
    ⟨1,fun _ ⟨n,e⟩ => e ▸ (center_bounds hw h1 n).2⟩ l)

theorem sandwich {m l : ℕ} (e : Bond) (he : e∈sites l l l) (deep : Interior m l e)
    (w : ℝ) (hw : 0<w) (h1 : w≤1) :
    centerCorr m w≤freeCorr l l l e w ∧ freeCorr l l l e w≤centerLimit w := by
  obtain ⟨hi,hj,hk⟩ := deep
  cases e with
  | x i j k => exact ⟨inner_x hi hj hk w hw h1,outer_x he w hw h1⟩
  | y i j k =>
    have x : Bond.x j k i∈sites l l l := (sites_x _ _ _ _ _ _).mpr (by
      obtain ⟨a,b,c⟩ := (sites_y _ _ _ _ _ _).mp he; exact ⟨b,c,a⟩)
    have eqn := cyc l _ x w hw h1
    change freeCorr l l l (.x j k i) w=freeCorr l l l (.y i j k) w at eqn
    rw [←eqn]; exact ⟨inner_x hj hk hi w hw h1,outer_x x w hw h1⟩
  | z i j k =>
    have x : Bond.x k i j∈sites l l l := (sites_x _ _ _ _ _ _).mpr (by
      obtain ⟨a,b,c⟩ := (sites_z _ _ _ _ _ _).mp he; exact ⟨c,a,b⟩)
    have eqn := cyc l _ he w hw h1
    change freeCorr l l l (.z i j k) w=freeCorr l l l (.x k i j) w at eqn
    rw [eqn]; exact ⟨inner_x hk hi hj w hw h1,outer_x x w hw h1⟩

open JetDisk130 LexThermo130 LimitWall130 CubicBranch130
def item (l : ℕ) (e : Bond) (j : ℕ) : ℝ := row ⟨l,l,l,e⟩ j
theorem item_series (l : ℕ) (e : Bond) (he : e∈sites l l l) (w : ℝ) (hw : |w|≤radius) :
    (∑' j : ℕ,item l e j*w^j)=1-freeCorr l l l e w := by
  simpa only [item,row,freeCorr,IntegerWall130.coefficient_integer] using
    RealJetValue130.free_spin_value l l l e he w hw

def av (k : ℕ) : ℝ := CubicBranch130.coeff k
theorem interior_jet (k : ℕ) : ∃ m,∀ l,∀ e∈sites l l l, Interior m l e →
    item l e k=av k := by
  obtain ⟨m,h⟩ := common_prefix stable (k+1)
  refine ⟨m,?_⟩
  intro l e he deep
  let A := av
  let B := item l e
  let D := fun j => (row (boxes m) j : ℝ)
  have a : Budget A radius (2/25) := budget_limit (LexStable130.stable_map stable (Int.cast (R:=ℝ))) (fun n => budget (boxes n))
  have b : Budget B radius (2/25) := budget ⟨l,l,l,e⟩
  have d : Budget D radius (2/25) := budget (boxes m)
  have lowerOrd (w : ℝ) (hw : 0<w) (hr : w<radius) :
      (∑' j : ℕ,A j*w^j)≤∑' j : ℕ,B j*w^j := by
    rw [show (∑' j : ℕ,B j*w^j)=_ from item_series _ _ he _ ((abs_of_pos hw).trans_le hr.le)]
    have e := (sandwich e he deep w hw (hr.le.trans (by norm_num))).2
    have ax : centerLimit w=1-∑' j : ℕ,A j*w^j := real_branch w hw hr
    linarith
  have upperOrd (w : ℝ) (hw : 0<w) (hr : w<radius) :
      (∑' j : ℕ,B j*w^j)≤∑' j : ℕ,D j*w^j := by
    have ha := (abs_of_pos hw).trans_le hr.le
    rw [show (∑' j : ℕ,B j*w^j)=_ from item_series _ _ he _ ha,
      show (∑' j : ℕ,D j*w^j)=_ from real_box _ ha m]
    exact sub_le_sub_left (sandwich e he deep w hw (hr.le.trans (by norm_num))).1 _
  have same (j : ℕ) (hj : j≤k) : D j=A j := by
    change (row (boxes m) j:ℝ)=(CubicBranch130.coeff j:ℝ)
    exact_mod_cast h m le_rfl j (by omega)
  have zz (j : ℕ) (hj : j≤k) : B j=A j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      have ab := LexOrder130.ordered (by norm_num : 0<radius) (by norm_num) A B a b lowerOrd j
        (fun i hi => (ih i hi (by omega)).symm)
      have bd := LexOrder130.ordered (by norm_num : 0<radius) (by norm_num) B D b d upperOrd j
        (fun i hi => (ih i hi (by omega)).trans (same i (by omega)).symm)
      exact le_antisymm (bd.trans_eq (same j hj)) ab
  exact zz k le_rfl

end
end InteriorBulk131
