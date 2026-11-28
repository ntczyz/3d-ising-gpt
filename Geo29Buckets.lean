import Geo29Strips
namespace Geo29
open Face
abbrev Wall := Face × ℤ
def nextFace : Face → Face | mm=>mp | mp=>mm | pm=>pp | pp=>pm
def aux (R : ℕ) (f : Face) : Wall := (nextFace f,-20*(R:ℤ))
def walls (R : ℕ) (f : Face) : List Wall :=
  ([mm,mp,pm,pp].filter (fun j => j != f)).bind (fun j =>
    ([-4,-3,-2,-1,0,1,2,3,4] : List ℤ).map (fun m => (j,m*R)))
def dist (p : P) (w : Wall) := (ell w.1 p-w.2).natAbs
def choose (p : P) : Wall → List Wall → Wall
  | a, [] => a
  | a, w::ws => choose p (if dist p w < dist p a then w else a) ws
theorem choose_spec (p : P) (a : Wall) (ws : List Wall) :
    (choose p a ws=a ∨ choose p a ws∈ws) ∧ dist p (choose p a ws)≤dist p a ∧
    ∀ z∈ws, dist p (choose p a ws)≤dist p z := by
  induction ws generalizing a with
  | nil => simp [choose]
  | cons w ws ih =>
    simp only [choose]
    by_cases h : dist p w < dist p a
    · rw [if_pos h]
      obtain ⟨m,l,r⟩:=ih w
      exact ⟨Or.inr (List.mem_cons.mpr m),l.trans h.le,fun z hz =>
        (List.mem_cons.mp hz).elim (fun e => e.symm ▸ l) (r z)⟩
    · rw [if_neg h]
      obtain ⟨m,l,r⟩:=ih a
      exact ⟨m.imp_right (List.mem_cons_of_mem w), l,fun z hz =>
        (List.mem_cons.mp hz).elim (fun e => e.symm ▸ l.trans (le_of_not_gt h)) (r z)⟩
def nearest (R : ℕ) (f : Face) (p : P) := choose p (aux R f) (walls R f)
def depth (R : ℕ) (f : Face) (p : P) := dist p (nearest R f p)/1000
theorem nonparallel (R : ℕ) (f : Face) (p : P) : (nearest R f p).1≠f := by
  rcases (choose_spec p (aux R f) (walls R f)).1 with hx|hx
  · change (choose _ _ _).1≠f
    rw [hx]; cases f <;> simp [aux,nextFace]
  · obtain ⟨j,hj,hm⟩ := List.mem_bind.mp hx
    obtain ⟨l,_,eq⟩ := List.mem_map.mp hm
    have he : (nearest R f p).1=j := congrArg Prod.fst eq.symm
    rw [he]
    simpa using (List.mem_filter.mp hj).2

theorem exists_bucket (D : ℕ) : ∃ j : ℕ, D < (j+1)^3 :=
  ⟨D, by nlinarith [Nat.zero_le (D^2),Nat.zero_le (D^3)]⟩
def index (D : ℕ) := Nat.find (exists_bucket D)
theorem index_bounds (D : ℕ) : (index D)^3≤D ∧ D<(index D+1)^3 := by
  constructor
  · cases e : index D with
    | zero => simp
    | succ j =>
      have hj : j<index D := by omega
      have low : ¬ D<(j+1)^3 := Nat.find_min (exists_bucket D) hj
      omega
  · exact Nat.find_spec (exists_bucket D)
theorem unique_bucket (D : ℕ) : D=0 ∨ ∃! k : ℕ, (k+1)^3≤D ∧ D<(k+2)^3 := by
  by_cases h : D=0
  · exact Or.inl h
  · right
    obtain ⟨a,b⟩ := index_bounds D
    cases e : index D with
    | zero => rw [e] at b; simp at b; omega
    | succ k =>
      rw [e] at a b
      change D<(k+2)^3 at b
      refine ⟨k,⟨a,b⟩,?_⟩
      intro j ⟨l,u⟩
      rcases lt_trichotomy j k with hk|he|hk
      · have p := Nat.pow_le_pow_left (show j+2≤k+1 by omega) 3
        omega
      · exact he
      · have p := Nat.pow_le_pow_left (show k+2≤j+1 by omega) 3
        omega

def tag (R : ℕ) (f : Face) (p : P) : Wall × Bool × ℕ :=
  let w := nearest R f p
  (w,decide (w.2≤ell w.1 p),index (depth R f p)-1)
noncomputable def packed (c : Cell) (R : ℕ) (f : Face) (d : Dir) (j : Wall × Bool × ℕ) :
    Finset P := by
  classical exact (owned c R f d).filter (fun p => 0<depth R f p ∧ tag R f p=j)
theorem packing_covers (c R f d p) (hp : p∈owned c R f d) :
    depth R f p=0 ∨ ∃! j, p∈packed c R f d j := by
  classical
  by_cases h : depth R f p=0
  · exact Or.inl h
  · right
    refine ⟨tag R f p,Finset.mem_filter.mpr ⟨hp,by omega,rfl⟩,?_⟩
    intro j hj
    exact (Finset.mem_filter.mp hj).2.2.symm
theorem cap_depth_small (R : ℕ) (f : Face) (p : P) (h : p∈sites R) :
    1000*depth R f p≤29*R := by
  have bound:= (choose_spec p (aux R f) (walls R f)).2.1
  change dist p (nearest R f p)≤dist p (aux R f) at bound
  have hm := Nat.div_mul_le_self (dist p (nearest R f p)) 1000
  change 1000*(dist p (nearest R f p)/1000)≤29*R
  have hx : dist p (aux R f)≤29*R := by
    simp only [sites,Finset.mem_product,Finset.mem_Icc] at h
    cases f <;> simp [dist,aux,nextFace,ell,sx,sy,OctaBins28.layer] <;> omega
  omega

theorem packed_card (c : Cell) (R : ℕ) (f : Face) (d : Dir) (w : Wall) (sg : Bool)
    (k : ℕ) (hr : 1≤R) :
    (packed c R f d (w,sg,k)).card≤49*1000*R*(k+1)^2 := by
  classical
  let t := if sg then w.2 else w.2-1000*((k+2:ℕ)^3:ℕ)+1-1000*((k+1:ℕ)^3:ℕ)
  by_cases hn : (packed c R f d (w,sg,k)).Nonempty
  · obtain ⟨v,hv⟩ := hn
    have ix (p) (hp : p∈packed c R f d (w,sg,k)) :
        p∈owned c R f d ∧ 0<depth R f p ∧ nearest R f p=w ∧
        decide (w.2≤ell w.1 p)=sg ∧ index (depth R f p)-1=k := by
      obtain ⟨ho,hd,ht⟩ := Finset.mem_filter.mp hp
      simp only [tag,Prod.mk.injEq] at ht
      exact ⟨ho,hd,ht.1,ht.1 ▸ ht.2.1,ht.2.2⟩
    have df : f≠w.1 := by
      have h := nonparallel R f v
      rw [(ix v hv).2.2.1] at h
      exact Ne.symm h
    apply (Finset.card_le_card (show packed c R f d (w,sg,k) ⊆ stripe c R f d w.1 t k 1000 from ?_)).trans
      (stripe_card _ _ _ _ _ _ _ _ hr df)
    intro p hp
    obtain ⟨ho,hd,hw,hs,hi⟩ := ix p hp
    obtain ⟨l,u⟩ := index_bounds (depth R f p)
    have iz : 0<index (depth R f p) := by
      by_contra h
      have e : index (depth R f p)=0 := by omega
      rw [e] at u
      simp at u
      omega
    have he : index (depth R f p)=k+1 := by omega
    rw [he] at l u
    change depth R f p < (k+2)^3 at u
    simp only [depth,hw,dist] at l u
    apply Finset.mem_filter.mpr
    refine ⟨ho,?_⟩
    have q1 : (↑((k+1)^3:ℕ):ℤ) = ((k:ℤ)+1)^3 := by push_cast; rfl
    have q2 : (↑((k+2)^3:ℕ):ℤ) = ((k:ℤ)+2)^3 := by push_cast; rfl
    cases sg <;> simp [t] at hs ⊢ <;> omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    simp
theorem depth_all_walls (R : ℕ) (f : Face) (p : P) (w : Wall) (hw : w∈walls R f) :
    1000*depth R f p ≤ dist p w := by
  have h := (choose_spec p (aux R f) (walls R f)).2.2 w hw
  change dist p (nearest R f p)≤dist p w at h
  exact (Nat.mul_div_le (dist p (nearest R f p)) 1000).trans h
end Geo29
