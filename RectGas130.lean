import Curl130
import WallGas130
namespace RectGas130
inductive Bond
  | x (i j k : Nat)
  | y (i j k : Nat)
  | z (i j k : Nat)
deriving DecidableEq
abbrev C := Nat × Nat × Nat
def xy : C → Finset Bond
  | (i,j,k) => {.x i j k,.y (i+1) j k,.y i j k,.x i (j+1) k}
def xz : C → Finset Bond
  | (i,j,k) => {.x i j k,.z (i+1) j k,.z i j k,.x i j (k+1)}
def yz : C → Finset Bond
  | (i,j,k) => {.y i j k,.z i (j+1) k,.z i j k,.y i j (k+1)}
def coords (X Y Z : Nat) : Finset C := (Finset.range X) ×ˢ ((Finset.range Y) ×ˢ (Finset.range Z))
def grid (X Y Z : Nat) : WallGas130.Grid Bond := ⟨
  ((coords X Y (Z+1)).image xy ∪ (coords X (Y+1) Z).image xz) ∪
  (coords (X+1) Y Z).image yz⟩
def field (s : Finset Bond) : Curl130.Bonds Bool :=
  ⟨fun i j k => decide (Bond.x i j k∈s),fun i j k => decide (Bond.y i j k∈s),fun i j k => decide (Bond.z i j k∈s)⟩

theorem even4 (a b c d : Bond) (h1 : a≠b) (h2 : a≠c) (h3 : a≠d)
    (h4 : b≠c) (h5 : b≠d) (h6 : c≠d) (s : Finset Bond) :
    Even (({a,b,c,d}:Finset Bond)∩s).card ↔ Curl130.plaquette (decide (a∈s))
      (decide (b∈s)) (decide (c∈s)) (decide (d∈s)) := by
  let f : Finset Bond := {a,b,c,d}
  have h : ({a,b,c,d}:Finset Bond)∩s = f.filter (·∈s) := by ext; simp [f]
  rw [h,Finset.card_filter]
  simp only [f,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,h1,h2,h3,h4,h5,h6,
    or_self,false_or,not_false_eq_true,Finset.sum_singleton]
  by_cases ea : a∈s <;> by_cases eb : b∈s <;> by_cases ec : c∈s <;> by_cases ed : d∈s <;>
    simp [ea,eb,ec,ed,Curl130.plaquette] <;> decide

theorem closed_iff (s : Finset Bond) (X Y Z : Nat) :
    (grid X Y Z).Closed s ↔ Curl130.EvenFaces (field s) X Y Z := by
  have bx (i j k : Nat) : Even (xy (i,j,k) ∩ s).card ↔ _ :=
    even4 _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) s
  have byz (i j k : Nat) : Even (yz (i,j,k) ∩ s).card ↔ _ :=
    even4 _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) s
  have bz (i j k : Nat) : Even (xz (i,j,k) ∩ s).card ↔ _ :=
    even4 _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) s
  constructor
  · intro h
    constructor
    · intro x y z hx hy hz; apply (bx x y z).1; apply h
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x,y,z),by simp [coords,hx,hy,hz]; omega,rfl⟩))
    · intro x y z hx hy hz; apply (bz x y z).1; apply h
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x,y,z),by simp [coords,hx,hy,hz]; omega,rfl⟩))
    · intro x y z hx hy hz; apply (byz x y z).1; apply h
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x,y,z),by simp [coords,hx,hy,hz]; omega,rfl⟩)
  · intro h f hf
    change f∈(_∪_)∪_ at hf
    simp only [Finset.mem_union,Finset.mem_image] at hf
    rcases hf with (⟨⟨i,j,k⟩,hg,rfl⟩|⟨⟨i,j,k⟩,hg,rfl⟩)|⟨⟨i,j,k⟩,hg,rfl⟩
    · apply (bx _ _ _).2
      simp only [coords,Finset.mem_product,Finset.mem_range] at hg
      exact h.xy _ _ _ hg.1 hg.2.1 (by omega)
    · apply (bz _ _ _).2
      simp only [coords,Finset.mem_product,Finset.mem_range] at hg
      exact h.xz _ _ _ hg.1 (by omega) hg.2.2
    · apply (byz _ _ _).2
      simp only [coords,Finset.mem_product,Finset.mem_range] at hg
      exact h.yz _ _ _ (by omega) hg.2.1 hg.2.2

def vertices (X Y Z : Nat) := Fin (X+1) × Fin (Y+1) × Fin (Z+1)
def sites (X Y Z : Nat) : Finset Bond :=
  ((coords X (Y+1) (Z+1)).image (fun (i,j,k) => Bond.x i j k) ∪
   (coords (X+1) Y (Z+1)).image (fun (i,j,k) => Bond.y i j k)) ∪
   (coords (X+1) (Y+1) Z).image (fun (i,j,k) => Bond.z i j k)
theorem sites_x (X Y Z i j k : Nat) :
    Bond.x i j k∈sites X Y Z ↔ i<X ∧ j≤Y ∧ k≤Z := by
  simp [sites,coords,Nat.lt_succ_iff]
  constructor
  · rintro ⟨_,_,_,h,rfl,rfl,rfl⟩; exact h
  · exact fun h => ⟨_,_,_,h,rfl,rfl,rfl⟩
theorem sites_y (X Y Z i j k : Nat) :
    Bond.y i j k∈sites X Y Z ↔ i≤X ∧ j<Y ∧ k≤Z := by
  simp [sites,coords,Nat.lt_succ_iff]
  constructor
  · rintro ⟨_,_,_,h,rfl,rfl,rfl⟩; exact h
  · exact fun h => ⟨_,_,_,h,rfl,rfl,rfl⟩
theorem sites_z (X Y Z i j k : Nat) :
    Bond.z i j k∈sites X Y Z ↔ i≤X ∧ j≤Y ∧ k<Z := by
  simp [sites,coords,Nat.lt_succ_iff]
  constructor
  · rintro ⟨_,_,_,h,rfl,rfl,rfl⟩; exact h
  · exact fun h => ⟨_,_,_,h,rfl,rfl,rfl⟩

def read (f : Curl130.Bonds Bool) : Bond → Bool
  | .x i j k => f.x i j k
  | .y i j k => f.y i j k
  | .z i j k => f.z i j k

def occupied (X Y Z : Nat) (s : Nat → Nat → Nat → Bool) :=
  (sites X Y Z).filter fun e => read (Curl130.gradient s) e
theorem decxor (a b : Bool) : (!decide (a=b)) = xor a b := by cases a <;> cases b <;> rfl
theorem field_x (s : Nat → Nat → Nat → Bool) (X Y Z i j k : Nat)
    (hi : i<X) (hj : j≤Y) (hk : k≤Z) :
    (field (occupied X Y Z s)).x i j k=xor (s i j k) (s (i+1) j k) := by
  simp [field,occupied,sites_x,hi,hj,hk,read,Curl130.gradient]
  exact decxor _ _
theorem field_y (s : Nat → Nat → Nat → Bool) (X Y Z i j k : Nat)
    (hi : i≤X) (hj : j<Y) (hk : k≤Z) :
    (field (occupied X Y Z s)).y i j k=xor (s i j k) (s i (j+1) k) := by
  simp [field,occupied,sites_y,hi,hj,hk,read,Curl130.gradient]
  exact decxor _ _
theorem field_z (s : Nat → Nat → Nat → Bool) (X Y Z i j k : Nat)
    (hi : i≤X) (hj : j≤Y) (hk : k<Z) :
    (field (occupied X Y Z s)).z i j k=xor (s i j k) (s i j (k+1)) := by
  simp [field,occupied,sites_z,hi,hj,hk,read,Curl130.gradient]
  exact decxor _ _

theorem induced (s : Nat → Nat → Nat → Bool) (X Y Z : Nat) :
    Curl130.Realizes xor (field (occupied X Y Z s)) X Y Z s := by
  constructor
  · intro i j k hi hj hk
    exact ((Curl130.between _ _ _).1 (field_x s X Y Z i j k hi hj hk)).symm
  · intro i j k hi hj hk
    exact ((Curl130.between _ _ _).1 (field_y s X Y Z i j k hi hj hk)).symm
  · intro i j k hi hj hk
    exact ((Curl130.between _ _ _).1 (field_z s X Y Z i j k hi hj hk)).symm

theorem occupation_closed (s : Nat → Nat → Nat → Bool) (X Y Z : Nat) :
    (grid X Y Z).Closed (occupied X Y Z s) := by
  apply (closed_iff _ _ _ _).2
  constructor
  · intro i j k hi hj hk
    rw [field_x s X Y Z i j k hi (by omega) hk,field_y s X Y Z (i+1) j k (by omega) hj hk,
      field_y s X Y Z i j k (by omega) hj hk,field_x s X Y Z i (j+1) k hi (by omega) hk]
    exact Curl130.square_gradient _ _ _ _
  · intro i j k hi hj hk
    rw [field_x s X Y Z i j k hi hj (by omega),field_z s X Y Z (i+1) j k (by omega) hj hk,
      field_z s X Y Z i j k (by omega) hj hk,field_x s X Y Z i j (k+1) hi hj (by omega)]
    exact Curl130.square_gradient _ _ _ _
  · intro i j k hi hj hk
    rw [field_y s X Y Z i j k hi hj (by omega),field_z s X Y Z i (j+1) k hi (by omega) hk,
      field_z s X Y Z i j k hi (by omega) hk,field_y s X Y Z i j (k+1) hi hj (by omega)]
    exact Curl130.square_gradient _ _ _ _

def extend {X Y Z : Nat} (s : vertices X Y Z → Bool) (x y z : Nat) :=
  if h : x≤X ∧ y≤Y ∧ z≤Z then s (⟨x,by omega⟩,⟨y,by omega⟩,⟨z,by omega⟩) else false

def encode (X Y Z : Nat) (s : vertices X Y Z → Bool) :
    Bool × (grid X Y Z).Config (sites X Y Z) :=
  (extend s 0 0 0, ⟨occupied X Y Z (extend s),Finset.filter_subset _ _,occupation_closed _ _ _ _⟩)

def decode (X Y Z : Nat) (q : Bool × (grid X Y Z).Config (sites X Y Z)) (v : vertices X Y Z) :=
  Curl130.pot xor (field q.2.val) q.1 v.1.val v.2.1.val v.2.2.val

theorem decode_encode (X Y Z : Nat) (s : vertices X Y Z → Bool) : decode X Y Z (encode X Y Z s)=s := by
  funext v
  rcases v with ⟨⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩⟩
  have eqn := Curl130.recover _ _ _ _ _ _ (induced (extend s) X Y Z) i j k (by omega) (by omega) (by omega)
  simpa [decode,encode,extend,show i≤X ∧ j≤Y ∧ k≤Z by omega] using eqn.symm

theorem encode_decode (X Y Z : Nat) (q : Bool × (grid X Y Z).Config (sites X Y Z)) :
    encode X Y Z (decode X Y Z q)=q := by
  let p := Curl130.pot xor (field q.2.val) q.1
  have f := ((Curl130.faces_iff _ X Y Z).1 ((closed_iff _ X Y Z).1 q.2.property.2) q.1).2
  have restrict (i j k : Nat) (hi : i≤X) (hj : j≤Y) (hk : k≤Z) : extend (decode X Y Z q) i j k=p i j k := by
    simp [extend,decode,p,hi,hj,hk]
  apply Prod.ext
  · change extend _ 0 0 0=_
    rw [restrict _ _ _ (by omega) (by omega) (by omega)]; rfl
  · apply Subtype.ext
    ext e
    by_cases h : e∈sites X Y Z
    · change e∈(sites X Y Z).filter _ ↔ _
      rw [Finset.mem_filter]
      simp only [h,true_and]
      cases e with
      | x i j k =>
        obtain ⟨hi,hj,hk⟩ := (sites_x _ _ _ _ _ _).1 h
        have eqn := (Curl130.between _ _ _).2 (f.x i j k hi hj hk).symm
        simp only [read,Curl130.gradient,restrict i j k (by omega) hj hk,restrict (i+1) j k (by omega) hj hk,
          p]
        rw [←eqn]
        simp [field] 
      | y i j k =>
        obtain ⟨hi,hj,hk⟩ := (sites_y _ _ _ _ _ _).1 h
        have eqn := (Curl130.between _ _ _).2 (f.y i j k hi hj hk).symm
        simp only [read,Curl130.gradient,restrict i j k hi (by omega) hk,restrict i (j+1) k hi (by omega) hk,p]
        rw [←eqn]
        simp [field]
      | z i j k =>
        obtain ⟨hi,hj,hk⟩ := (sites_z _ _ _ _ _ _).1 h
        have eqn := (Curl130.between _ _ _).2 (f.z i j k hi hj hk).symm
        simp only [read,Curl130.gradient,restrict i j k hi hj (by omega),restrict i j (k+1) hi hj (by omega),p]
        rw [←eqn]
        simp [field]
    · exact iff_of_false (fun h' => h (Finset.mem_filter.mp h').1) (fun h' => h (q.2.property.1 h'))

noncomputable def spinWall (X Y Z : Nat) : (vertices X Y Z → Bool) ≃
    Bool × (grid X Y Z).Config (sites X Y Z) :=
  ⟨encode X Y Z,decode X Y Z,decode_encode X Y Z,encode_decode X Y Z⟩

instance vDec (X Y Z : Nat) : DecidableEq (vertices X Y Z) := by unfold vertices; infer_instance
instance vFintype (X Y Z : Nat) : Fintype (vertices X Y Z) := by unfold vertices; infer_instance
open scoped BigOperators
theorem physical {R : Type} [CommSemiring R] (X Y Z : Nat) (w : Bond → R) :
    (∑ s : vertices X Y Z → Bool, ∏ e ∈ occupied X Y Z (extend s), w e) =
      2*(grid X Y Z).Z w (sites X Y Z) := by
  classical
  calc
    _ = ∑ q : Bool × (grid X Y Z).Config (sites X Y Z), ∏ e ∈ q.2.val,w e :=
      Fintype.sum_equiv (spinWall X Y Z) _ _ (by intro s; rfl)
    _ = _ := by simp [Fintype.sum_prod_type,WallGas130.Grid.Z,two_mul,Fintype.sum_bool]

def Pinned (X Y Z : Nat) (root : Bool) (u : Finset Bond) :=
  {s : vertices X Y Z → Bool // (encode X Y Z s).1=root ∧ (encode X Y Z s).2.val⊆u}

noncomputable def pinWall (X Y Z : Nat) (root : Bool) (u : Finset Bond) (sub : u⊆sites X Y Z) :
    Pinned X Y Z root u ≃ (grid X Y Z).Config u where
  toFun s := ⟨(encode X Y Z s.val).2.val,s.property.2,(encode X Y Z s.val).2.property.2⟩
  invFun d :=
    let D : (grid X Y Z).Config (sites X Y Z) := ⟨d.val,d.property.1.trans sub,d.property.2⟩
    ⟨decode X Y Z (root,D),by rw [encode_decode]; exact ⟨rfl,d.property.1⟩⟩
  left_inv s := by
    apply Subtype.ext
    change decode X Y Z (_,_) = _
    have q : (root,(encode X Y Z s.val).2)=encode X Y Z s.val := Prod.ext s.property.1.symm rfl
    exact (congrArg (decode X Y Z) q).trans (decode_encode X Y Z s.val)
  right_inv d := by
    apply Subtype.ext
    change (encode X Y Z (decode X Y Z (_, _))).2.val=d.val
    rw [encode_decode]

noncomputable instance pinFintype (X Y Z : Nat) (root : Bool) (u : Finset Bond) :
    Fintype (Pinned X Y Z root u) := by classical unfold Pinned; exact Fintype.ofFinite _

theorem physical_pin {R : Type} [CommSemiring R] (X Y Z : Nat) (root : Bool)
    (u : Finset Bond) (sub : u⊆sites X Y Z) (w : Bond → R) :
    (∑ s : Pinned X Y Z root u, ∏ e ∈ occupied X Y Z (extend s.val),w e)=(grid X Y Z).Z w u :=
  Fintype.sum_equiv (pinWall X Y Z root u sub) _ _ (by intro s; rfl)

def Tangent (X Y Z : Nat) : Bond → Prop
  | .x _ j k => j=0 ∨ j=Y ∨ k=0 ∨ k=Z
  | .y i _ k => i=0 ∨ i=X ∨ k=0 ∨ k=Z
  | .z i j _ => i=0 ∨ i=X ∨ j=0 ∨ j=Y
noncomputable def inside (X Y Z : Nat) : Finset Bond := by
  classical exact (sites X Y Z).filter (fun e => ¬Tangent X Y Z e)
def AllShell {X Y Z} (root : Bool) (s : vertices X Y Z → Bool) :=
  ∀ i j k, i≤X → j≤Y → k≤Z → (i=0 ∨ i=X ∨ j=0 ∨ j=Y ∨ k=0 ∨ k=Z) → extend s i j k=root

theorem plus_shell {X Y Z : Nat} (root : Bool) (s : vertices X Y Z → Bool) :
    AllShell root s ↔ (encode X Y Z s).1=root ∧ (encode X Y Z s).2.val ⊆ inside X Y Z := by
  classical
  let p := extend s
  let S := occupied X Y Z p
  constructor
  · intro all
    refine ⟨all 0 0 0 (by omega) (by omega) (by omega) (Or.inl rfl),?_⟩
    intro e he
    obtain ⟨site,dis⟩ := Finset.mem_filter.mp (show e∈S from he)
    refine Finset.mem_filter.mpr ⟨site,?_⟩
    intro tan
    cases e with
    | x i j k =>
      obtain ⟨hi,hj,hk⟩ := (sites_x _ _ _ _ _ _).mp site
      change xor (extend s i j k) (extend s (i+1) j k)=true at dis
      rw [all _ _ _ (by omega) hj hk (Or.inr (Or.inr tan)),
        all _ _ _ (by omega) hj hk (Or.inr (Or.inr tan))] at dis
      simp at dis
    | y i j k =>
      obtain ⟨hi,hj,hk⟩ := (sites_y _ _ _ _ _ _).mp site
      change xor (extend s i j k) (extend s i (j+1) k)=true at dis
      change i=0 ∨ i=X ∨ k=0 ∨ k=Z at tan
      rw [all _ _ _ hi (by omega) hk (by tauto),all _ _ _ hi (by omega) hk (by tauto)] at dis
      simp at dis
    | z i j k =>
      obtain ⟨hi,hj,hk⟩ := (sites_z _ _ _ _ _ _).mp site
      change xor (extend s i j k) (extend s i j (k+1))=true at dis
      change i=0 ∨ i=X ∨ j=0 ∨ j=Y at tan
      rw [all _ _ _ hi hj (by omega) (by tauto),all _ _ _ hi hj (by omega) (by tauto)] at dis
      simp at dis
  · intro ⟨rt,sub⟩
    have noT (e : Bond) (ht : Tangent X Y Z e) : e∉S :=
      fun h => (Finset.mem_filter.mp (show e∈inside X Y Z from sub h)).2 ht
    have quiet : Curl130.Quiet (field S) X Y Z :=
      ⟨fun i j k _ _ _ h => by simp [field,noT (.x i j k) h],
       fun i j k _ _ _ h => by simp [field,noT (.y i j k) h],
       fun i j k _ _ _ h => by simp [field,noT (.z i j k) h]⟩
    intro i j k hi hj hk bnd
    exact (Curl130.shell_constant _ _ _ _ p (induced _ _ _ _) quiet _ _ _ hi hj hk bnd).trans rt

noncomputable def shellWall (X Y Z : Nat) (root : Bool) :
    {s : vertices X Y Z → Bool // AllShell root s} ≃ (grid X Y Z).Config (inside X Y Z) := by
  classical
  exact (Equiv.subtypeEquivRight (plus_shell root)).trans (pinWall X Y Z root _ (Finset.filter_subset _ _))

noncomputable instance shellFintype {X Y Z : Nat} (root : Bool) :
    Fintype {s : vertices X Y Z → Bool // AllShell root s} :=
  Fintype.ofEquiv _ (shellWall X Y Z root).symm

theorem physical_shell {R : Type} [CommSemiring R] (X Y Z : Nat) (root : Bool) (w : Bond → R) :
    (∑ s : {s : vertices X Y Z → Bool // AllShell root s},
      ∏ e ∈ occupied X Y Z (extend s.val),w e)=(grid X Y Z).Z w (inside X Y Z) :=
  Fintype.sum_equiv (shellWall X Y Z root) _ _ (by intro s; rfl)

end RectGas130









