import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
namespace ShellGeom130
structure P where
  x : Nat
  y : Nat
  z : Nat
deriving DecidableEq
def rot (p : P) : P := ⟨p.y,p.z,p.x⟩
def inv (p : P) : P := rot (rot p)
def bounds (m p : P) := p.x≤m.x ∧ p.y≤m.y ∧ p.z≤m.z
def side (a m : Nat) := a=0 ∨ a=m
def shell (m p : P) := bounds m p ∧ (side p.x m.x ∨ side p.y m.y ∨ side p.z m.z)
def near (a b : Nat) := a+1=b ∨ b+1=a
def ax (m p q : P) := near p.x q.x ∧ p.y=q.y ∧ p.z=q.z ∧ (side p.y m.y ∨ side p.z m.z)
def tangent (m p q : P) := bounds m p ∧ bounds m q ∧
  (ax m p q ∨ ax (rot m) (rot p) (rot q) ∨ ax (inv m) (inv p) (inv q))
def Reach (m p q : P) := Relation.ReflTransGen (tangent m) p q
theorem rotate_edge {m p q : P} (h : tangent m p q) : tangent (rot m) (rot p) (rot q) := by
  obtain ⟨⟨a,b,c⟩,⟨d,e,f⟩,g⟩:=h
  exact ⟨⟨b,c,a⟩,⟨e,f,d⟩,g.elim (fun v => Or.inr (Or.inr v))
    (fun v => v.elim Or.inl (fun v => Or.inr (Or.inl v)))⟩
theorem rotate_path {m p q : P} (h : Reach m p q) : Reach (rot m) (rot p) (rot q) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ a ih => exact Relation.ReflTransGen.tail ih (rotate_edge a)
theorem xleg (m : P) (a b c : Nat) (hx : a≤m.x) (hy : b≤m.y) (hz : c≤m.z)
    (rim : side b m.y ∨ side c m.z) : Reach m ⟨a,b,c⟩ ⟨0,b,c⟩ := by
  induction a with
  | zero => exact .refl
  | succ a ih =>
    have h : tangent m ⟨a+1,b,c⟩ ⟨a,b,c⟩ :=
      ⟨⟨hx,hy,hz⟩,⟨Nat.le_trans (Nat.le_succ _) hx,hy,hz⟩,Or.inl ⟨Or.inr rfl,rfl,rfl,rim⟩⟩
    exact (Relation.ReflTransGen.single h).trans (ih (by omega))
theorem yleg (m : P) (a b c : Nat) (hx : a≤m.x) (hy : b≤m.y) (hz : c≤m.z)
    (rim : side c m.z ∨ side a m.x) : Reach m ⟨a,b,c⟩ ⟨a,0,c⟩ :=
  rotate_path (rotate_path (xleg (rot m) b c a hy hz hx rim))
theorem zleg (m : P) (a b c : Nat) (hx : a≤m.x) (hy : b≤m.y) (hz : c≤m.z)
    (rim : side a m.x ∨ side b m.y) : Reach m ⟨a,b,c⟩ ⟨a,b,0⟩ :=
  rotate_path (xleg (inv m) c a b hz hx hy rim)
theorem connected_origin (m p : P) (hs : shell m p) : Reach m p ⟨0,0,0⟩ := by
  obtain ⟨⟨a,b,c⟩,sc⟩:=hs
  rcases sc with f|f|f
  · exact (yleg m _ _ _ a b c (Or.inr f)).trans ((zleg m _ _ _ a (by omega) c
      (Or.inr (Or.inl rfl))).trans (xleg m _ _ _ a (by omega) (by omega) (Or.inl (Or.inl rfl))))
  · exact (xleg m _ _ _ a b c (Or.inl f)).trans ((zleg m _ _ _ (by omega) b c
      (Or.inl (Or.inl rfl))).trans (yleg m _ _ _ (by omega) b (by omega) (Or.inl (Or.inl rfl))))
  · exact (xleg m _ _ _ a b c (Or.inr f)).trans ((yleg m _ _ _ (by omega) b c
      (Or.inl f)).trans (zleg m _ _ _ (by omega) (by omega) c (Or.inl (Or.inl rfl))))

-- At each point of the transverse rectangle perimeter there are two distinct
-- neighbors on that perimeter. The original axial bond and its copies there
-- bound the two square faces in question.
structure RimStep (m k a b : Nat) (p : Nat × Nat) : Prop where
  ybound : p.1≤m
  zbound : p.2≤k
  move : (near a p.1 ∧ p.2=b ∧ side b k) ∨ (near b p.2 ∧ p.1=a ∧ side a m)

theorem two_steps (m k a b : Nat) (hm : 0<m) (hk : 0<k) (ha : a≤m) (hb : b≤k)
    (rim : side a m ∨ side b k) :
    ∃ p q : Nat × Nat, p≠q ∧ RimStep m k a b p ∧ RimStep m k a b q := by
  have inward (s z : Nat) (hz : 0<z) (hs : s≤z) :
      ∃ t, t≤z ∧ near s t := by
    by_cases e : s=0
    · exact ⟨1,by omega,Or.inl (by omega)⟩
    · exact ⟨s-1,by omega,Or.inr (by omega)⟩
  by_cases fa : side a m
  · by_cases fb : side b k
    · obtain ⟨a',A,ha'⟩:=inward a m hm ha
      obtain ⟨b',B,hb'⟩:=inward b k hk hb
      refine ⟨(a',b),(a,b'),?_,⟨A,hb,Or.inl ⟨ha',rfl,fb⟩⟩,⟨ha,B,Or.inr ⟨hb',rfl,fa⟩⟩⟩
      intro eq
      have e := congrArg Prod.fst eq
      change a'=a at e
      unfold near at ha'; omega
    · unfold side at fb
      exact ⟨(a,b-1),(a,b+1),by simp,
        ⟨ha,by omega,Or.inr ⟨Or.inr (by dsimp; omega),rfl,fa⟩⟩,
        ⟨ha,by dsimp; omega,Or.inr ⟨Or.inl rfl,rfl,fa⟩⟩⟩
  · have fb := rim.resolve_left fa
    unfold side at fa
    exact ⟨(a-1,b),(a+1,b),by simp,
      ⟨by dsimp; omega,hb,Or.inl ⟨Or.inr (by dsimp; omega),rfl,fb⟩⟩,
      ⟨by dsimp; omega,hb,Or.inl ⟨Or.inl rfl,rfl,fb⟩⟩⟩
abbrev Tag := Bool × Fin 3
def eds : List (Tag × Tag) :=
  [((false,0),(true,0)),((false,0),(false,1)),((false,1),(true,1)),((true,1),(true,0)),
   ((false,0),(false,2)),((false,2),(true,2)),((true,2),(true,0))]
def pairs (t : Tag × Tag) : Finset Tag := {t.1,t.2}
def failing (q : Tag → Bool) :=
  (((eds.filter (fun e => q e.1 != q e.2)).map pairs).toFinset)
theorem seven_distinct : (eds.map pairs).Nodup := by decide
theorem three_of_seven (q : Tag → Bool) (h : q (false,0) ≠ q (true,0)) :
    3 ≤ (failing q).card := by revert q; native_decide

def pattern (m p r : P) (f : Tag → P) :=
  Function.Injective f ∧ f (false,0)=p ∧ f (true,0)=r ∧
    ∀ e∈eds,tangent m (f e.1) (f e.2)

theorem reverse_tangent {m p q : P} (h : tangent m p q) : tangent m q p := by
  have flip {a b d} (g : ax a b d) : ax a d b := by
    obtain ⟨h,x,y,r⟩:=g
    exact ⟨h.symm,x.symm,y.symm,by rw [←x,←y]; exact r⟩
  exact ⟨h.2.1,h.1,h.2.2.imp flip (Or.imp flip flip)⟩

theorem axialPattern (m p r : P) (hm : 0<m.y ∧ 0<m.z) (hp : bounds m p)
    (hr : bounds m r) (ha : ax m p r) : ∃ f, pattern m p r f := by
  rcases p with ⟨x,y,z⟩; rcases r with ⟨v,b,c⟩
  obtain ⟨nn,hb,hc,rim⟩:=ha
  change y=b at hb; change z=c at hc; subst b; subst c
  obtain ⟨u,t,ut,hu,ht⟩:=two_steps m.y m.z y z hm.1 hm.2 hp.2.1 hp.2.2 rim
  let Y : Fin 3 → Nat × Nat := ![(y,z),u,t]
  let X : Bool → Nat := fun b => if b then v else x
  have np (q : Nat × Nat) (h : RimStep m.y m.z y z q) : q≠(y,z) := by
    intro he; subst q
    rcases h.move with ⟨n,_,_⟩|⟨n,_,_⟩ <;> dsimp [near] at n <;> omega
  have yi : Function.Injective Y := by
    intro i j
    have a:=np u hu; have b:=np t ht
    fin_cases i <;> fin_cases j <;> simp [Y] <;> aesop
  have xi : Function.Injective X := by
    intro i j
    change x+1=v ∨ v+1=x at nn
    cases i <;> cases j <;> simp [X] <;> omega
  let f : Tag → P := fun a => ⟨X a.1,(Y a.2).1,(Y a.2).2⟩
  have inj : Function.Injective f := by
    intro i j eq
    exact Prod.ext (xi (congrArg P.x eq)) (yi (Prod.ext (congrArg P.y eq) (congrArg P.z eq)))
  have build (s : Nat × Nat) (h : RimStep m.y m.z y z s) :
      tangent m ⟨x,y,z⟩ ⟨x,s.1,s.2⟩ ∧
      tangent m ⟨x,s.1,s.2⟩ ⟨v,s.1,s.2⟩ ∧
      tangent m ⟨v,s.1,s.2⟩ ⟨v,y,z⟩ := by
    have lat (a : Nat) (h' : a≤m.x) : tangent m ⟨a,y,z⟩ ⟨a,s.1,s.2⟩ := by
      refine ⟨⟨h',hp.2.1,hp.2.2⟩,⟨h',h.ybound,h.zbound⟩,?_⟩
      rcases h.move with ⟨n,e,w⟩|⟨n,e,w⟩
      · exact Or.inr (Or.inl ⟨n,e.symm,rfl,Or.inl w⟩)
      · exact Or.inr (Or.inr ⟨n,rfl,e.symm,Or.inr w⟩)
    refine ⟨lat _ hp.1,⟨⟨hp.1,h.ybound,h.zbound⟩,⟨hr.1,h.ybound,h.zbound⟩,
      Or.inl ⟨nn,rfl,rfl,?_⟩⟩,reverse_tangent (lat _ hr.1)⟩
    rcases h.move with ⟨_,e,w⟩|⟨_,e,w⟩
    · exact Or.inr (e ▸ w)
    · exact Or.inl (e ▸ w)
  have orig : tangent m ⟨x,y,z⟩ ⟨v,y,z⟩ := ⟨hp,hr,Or.inl ⟨nn,rfl,rfl,rim⟩⟩
  refine ⟨f,inj,rfl,rfl,?_⟩
  intro e h
  have a:= build u hu
  have b:= build t ht
  simp only [eds,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact orig
  · exact a.1
  · exact a.2.1
  · exact a.2.2
  · exact b.1
  · exact b.2.1
  · exact b.2.2

theorem rotate_pattern {m p r} {f : Tag → P} (h : pattern m p r f) :
    pattern (rot m) (rot p) (rot r) (rot ∘ f) := by
  refine ⟨?_,congrArg rot h.2.1,congrArg rot h.2.2.1,fun e he => rotate_edge (h.2.2.2 e he)⟩
  intro i j eq
  exact h.1 (congrArg inv eq)

theorem every_edge (m p r : P) (h : 0<m.x ∧ 0<m.y ∧ 0<m.z) (e : tangent m p r) :
    ∃ f, pattern m p r f := by
  have e1:=rotate_edge e
  have e2:=rotate_edge e1
  rcases e.2.2 with a|b|c
  · exact axialPattern m p r h.2 e.1 e.2.1 a
  · obtain ⟨f,hf⟩:=axialPattern (rot m) (rot p) (rot r) ⟨h.2.2,h.1⟩ e1.1 e1.2.1 b
    exact ⟨_,rotate_pattern (rotate_pattern hf)⟩
  · obtain ⟨f,hf⟩:=axialPattern (inv m) (inv p) (inv r) ⟨h.1,h.2.1⟩ e2.1 e2.2.1 c
    exact ⟨_,rotate_pattern hf⟩
theorem three_real_edges (m : P) (h : 0<m.x ∧ 0<m.y ∧ 0<m.z)
    (s : P → Bool) (C : Finset (Finset P))
    (include_bad : ∀ p r,tangent m p r → s p ≠ s r → {p,r}∈C)
    {p r : P} (edge : tangent m p r) (non : s p≠s r) : 3≤C.card := by
  obtain ⟨f,hf⟩:=every_edge m p r h edge
  let g : Tag ↪ P := ⟨f,hf.1⟩
  let S := failing (s ∘ f)
  have different : (s ∘ f) (false,0) ≠ (s ∘ f) (true,0) := by
    simpa [Function.comp,hf.2.1,hf.2.2.1] using non
  have lb : 3≤S.card := three_of_seven _ different
  let H : Finset Tag ↪ Finset P := ⟨Finset.map g,Finset.map_injective g⟩
  have sub : S.map H ⊆ C := by
    intro t ht
    obtain ⟨w,hw,rfl⟩:=Finset.mem_map.mp ht
    change w ∈ ((eds.filter _).map pairs).toFinset at hw
    obtain ⟨e,he,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hw)
    obtain ⟨mem,ne⟩:=List.mem_filter.mp he
    have diff : s (f e.1)≠s (f e.2) := by simpa using ne
    change Finset.map g {e.1,e.2}∈C
    simpa using include_bad _ _ (hf.2.2.2 e mem) diff
  have z:=Finset.card_le_card sub
  simpa using le_trans (show 3≤(S.map H).card by simpa using lb) z

theorem nonconstant_shell (m : P) (h : 0<m.x ∧ 0<m.y ∧ 0<m.z)
    (s : P → Bool) (C : Finset (Finset P))
    (include_bad : ∀ p r,tangent m p r → s p ≠ s r → {p,r}∈C)
    {p r : P} (hp : shell m p) (hr : shell m r) (non : s p≠s r) : 3≤C.card := by
  by_contra bad
  have const : ∀ p r,tangent m p r → s p=s r := by
    intro a b h'
    by_contra neq
    exact bad (three_real_edges m h s C include_bad h' neq)
  have mono {a b} (path : Reach m a b) : s a=s b := by
    induction path with
    | refl => rfl
    | tail _ step ih => exact ih.trans (const _ _ step)
  exact non ((mono (connected_origin m p hp)).trans (mono (connected_origin m r hr)).symm)
end ShellGeom130



