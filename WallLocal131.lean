import WallGas130
import JetDisk130
import ShellJet130

namespace WallLocal131
open scoped BigOperators
open WallGas130 JetDisk130
noncomputable section
variable {B : Type} [DecidableEq B] (G : Grid B)

-- The height has oscillation at most one on each face.
def Lipschitz (h : B → Nat) := ∀ f∈G.faces,∀ x∈f,∀ y∈f,h x≤h y+1

def splice (h : B → Nat) (r : Nat) (d t : Finset B) :=
  (d.filter (fun x => r≤h x)) ∪ (t.filter (fun x => h x<r))

theorem mem_splice (h : B → Nat) (r : Nat) (d t : Finset B) (x : B) :
    x∈splice h r d t ↔ (x∈d ∧ r≤h x) ∨ (x∈t ∧ h x<r) := by simp [splice]

theorem conserved (h : B → Nat) (r : Nat) (d t : Finset B) :
    (splice h r d t).card+(splice h r t d).card=d.card+t.card := by
  classical
  have dis (a b : Finset B) : Disjoint (a.filter (fun x => r≤h x)) (b.filter (fun x => h x<r)) :=
    Finset.disjoint_left.mpr (fun _ ha hb => (Nat.not_lt_of_ge (Finset.mem_filter.mp ha).2) (Finset.mem_filter.mp hb).2)
  have split (a : Finset B) : (a.filter (fun x => r≤h x)).card+(a.filter (fun x => h x<r)).card=a.card := by
    simpa only [not_le] using Finset.filter_card_add_filter_neg_card_eq_card (s:=a) (p:=fun x => r≤h x)
  simp only [splice,Finset.card_union_of_disjoint (dis _ _)]
  have hd := split d
  have ht := split t
  omega

theorem closed_splice {h : B → Nat} (lip : Lipschitz G h) {r : Nat} {d t : Finset B}
    (hd : G.Closed d) (ht : G.Closed t) (gap : ∀ x∈d∪t,h x≠r) :
    G.Closed (splice h r d t) := by
  intro f hf
  by_cases left : ∃ x∈f,x∈d∪t ∧ h x<r
  · obtain ⟨x,hx,_,hi⟩ := left
    have inner (y : B) (hy : y∈f) (mem : y∈d∪t) : h y<r := by
      have near := lip f hf y hy x hx
      have ne := gap y mem
      omega
    have eqn : f∩splice h r d t=f∩t := by
      ext y
      simp only [Finset.mem_inter,mem_splice]
      constructor
      · rintro ⟨hy,⟨hd',out⟩|⟨ht',_⟩⟩
        · exact False.elim ((Nat.not_lt_of_ge out) (inner y hy (Finset.mem_union_left _ hd')))
        · exact ⟨hy,ht'⟩
      · rintro ⟨hy,ht'⟩
        exact ⟨hy,Or.inr ⟨ht',inner y hy (Finset.mem_union_right _ ht')⟩⟩
    rw [eqn]; exact ht f hf
  · have outer (y : B) (hy : y∈f) (mem : y∈d∪t) : r≤h y :=
      Nat.le_of_not_lt (fun hi => left ⟨y,hy,mem,hi⟩)
    have eqn : f∩splice h r d t=f∩d := by
      ext y
      simp only [Finset.mem_inter,mem_splice]
      constructor
      · rintro ⟨hy,⟨hd',_⟩|⟨ht',hi⟩⟩
        · exact ⟨hy,hd'⟩
        · exact False.elim ((Nat.not_lt_of_ge (outer y hy (Finset.mem_union_right _ ht'))) hi)
      · rintro ⟨hy,hd'⟩
        exact ⟨hy,Or.inl ⟨hd',outer y hy (Finset.mem_union_left _ hd')⟩⟩
    rw [eqn]; exact hd f hf

def emptyLevel (h : B → Nat) (n : Nat) (s : Finset B) :=
  (Finset.Icc 1 (n+1)) \ s.image h
def splitAt (h : B → Nat) (n : Nat) (s : Finset B) : Nat :=
  if t : (emptyLevel h n s).Nonempty then (emptyLevel h n s).min' t else 0
theorem selected (h : B → Nat) (n : Nat) (s : Finset B) :
    splitAt h n s≤n+1 ∧ ∀ x∈s,h x≠splitAt h n s ∨ splitAt h n s=0 := by
  unfold splitAt
  split
  · rename_i t
    obtain ⟨hr,no⟩ := Finset.mem_sdiff.mp ((emptyLevel h n s).min'_mem t)
    exact ⟨(Finset.mem_Icc.mp hr).2,fun x hx => Or.inl (fun e => no (Finset.mem_image.mpr ⟨x,hx,e⟩))⟩
  · simp
theorem positive_level (h : B → Nat) (n : Nat) (s : Finset B) (small : s.card≤n) :
    0<splitAt h n s := by
  have ne : (emptyLevel h n s).Nonempty := by
    by_contra empty
    have sub : Finset.Icc 1 (n+1)⊆s.image h := by
      intro a ha
      by_contra miss
      exact empty ⟨a,Finset.mem_sdiff.mpr ⟨ha,miss⟩⟩
    have count := (Finset.card_le_card sub).trans Finset.card_image_le
    simp at count
    omega
  unfold splitAt
  rw [dif_pos ne]
  exact (Finset.mem_Icc.mp (Finset.mem_sdiff.mp ((emptyLevel h n s).min'_mem ne)).1).1

variable (h : B → Nat) (n : Nat) (u v : Finset B) (sub : v⊆u)
  (core : ∀ x∈u,h x≤n → x∈v) (lip : Lipschitz G h)
abbrev Pair := G.Config u × G.Config v
def swap (p : Pair G u v) : Pair G u v := by
  let d := p.1.val
  let t := p.2.val
  let r := splitAt h n (d∪t)
  have sel := selected h n (d∪t)
  by_cases z : r=0
  · exact p
  · have gap : ∀ x∈d∪t,h x≠r := fun x hx => (sel.2 x hx).resolve_right z
    refine (⟨splice h r d t,?_,closed_splice G lip p.1.property.2 p.2.property.2 gap⟩,
      ⟨splice h r t d,?_,closed_splice G lip p.2.property.2 p.1.property.2 (by rwa [Finset.union_comm])⟩)
    · intro x hx
      rcases (mem_splice _ _ _ _ _).mp hx with ⟨m,_⟩|⟨m,_⟩
      · exact p.1.property.1 m
      · exact sub (p.2.property.1 m)
    · intro x hx
      rcases (mem_splice _ _ _ _ _).mp hx with ⟨m,_⟩|⟨m,hi⟩
      · exact p.2.property.1 m
      · exact core x (p.1.property.1 m) (Nat.le_of_lt_succ (lt_of_lt_of_le hi sel.1))

theorem swap_sets (p : Pair G u v) :
    let q := swap G h n u v sub core lip p
    let r := splitAt h n (p.1.val∪p.2.val)
    q.1.val=splice h r p.1.val p.2.val ∧ q.2.val=splice h r p.2.val p.1.val := by
  dsimp only [swap]
  split
  · rename_i z
    simp [z,splice]
  · exact ⟨rfl,rfl⟩

theorem invol : Function.Involutive (swap G h n u v sub core lip) := by
  intro p
  let q := swap G h n u v sub core lip p
  obtain ⟨a,b⟩ := swap_sets G h n u v sub core lip p
  have same : q.1.val∪q.2.val=p.1.val∪p.2.val := by
    change _ at a b
    dsimp only [q]
    rw [a,b]
    ext x
    simp only [Finset.mem_union,mem_splice]
    by_cases k : h x < splitAt h n (p.1.val∪p.2.val) <;> simp [k,Nat.le_of_not_lt, Nat.not_le_of_lt]
    tauto
  obtain ⟨a',b'⟩ := swap_sets G h n u v sub core lip q
  rw [same] at a' b'
  apply Prod.ext <;> apply Subtype.ext
  · rw [a']; change _ at a b
    dsimp only [q]; rw [a,b]
    ext x; simp only [mem_splice]
    by_cases k : h x < splitAt h n (p.1.val∪p.2.val) <;> simp [k,Nat.not_le_of_lt, Nat.le_of_not_lt]
  · rw [b']; dsimp only [q]; rw [a,b]
    ext x; simp only [mem_splice]
    by_cases k : h x < splitAt h n (p.1.val∪p.2.val) <;> simp [k,Nat.not_le_of_lt, Nat.le_of_not_lt]

open ShellJet130 PowerSeries
def energy (u : Finset B) (d : G.Config u) := d.val.card
def missing (u : Finset B) (a : B) (d : G.Config u) : ℝ := if a∈d.val then 0 else 1
theorem vac (s : Finset B) : mass (energy G s) (fun _ => (1:ℝ))=G.Z weights s := by
  simp [mass,energy,Grid.Z,weights]
def without (s : Finset B) (a : B) :
    {d : G.Config s // a∉d.val} ≃ G.Config (s.erase a) where
  toFun d := ⟨d.val.val,fun x hx => Finset.mem_erase.mpr ⟨fun e => d.property (e ▸ hx),d.val.property.1 hx⟩,d.val.property.2⟩
  invFun d := ⟨⟨d.val,d.property.1.trans (Finset.erase_subset _ _),d.property.2⟩,
    fun ha => (Finset.not_mem_erase _ _) (d.property.1 ha)⟩
  left_inv _ := rfl
  right_inv _ := rfl
theorem erased (s : Finset B) (a : B) :
    mass (energy G s) (missing G s a)=G.Z weights (s.erase a) := by
  classical
  let f (d : G.Config s) := (X : Series)^d.val.card
  calc
    _ = ∑ d : G.Config s,if a∉d.val then f d else 0 := by
      apply Finset.sum_congr rfl
      intro d _
      by_cases h : a∈d.val <;> simp [missing,h,f,energy]
    _ = ∑ d : {d : G.Config s // a∉d.val},f d.val := by
      rw [←Finset.sum_filter]
      exact Finset.sum_subtype _ (by simp) f
    _ = _ := Fintype.sum_equiv (without G s a) _ _ (by intro d; simp [f,without,weights])

theorem local_coeff (a : B) (root : h a=0) (k : Nat) (hk : k≤n) :
    c (defectSeries G u a) k=c (defectSeries G v a) k := by
  have low (p : Pair G u v) (hp : energy G u p.1+energy G v p.2≤n) :
      let q := swap G h n u v sub core lip p
      energy G u q.1+energy G v q.2=energy G u p.1+energy G v p.2 ∧
      (1:ℝ)*1*(missing G u a q.1-missing G v a q.2) =
        -(1*1*(missing G u a p.1-missing G v a p.2)) := by
    dsimp only
    obtain ⟨e1,e2⟩ := swap_sets G h n u v sub core lip p
    have r := positive_level h n (p.1.val∪p.2.val) ((Finset.card_union_le _ _).trans hp)
    have inside : h a<splitAt h n (p.1.val∪p.2.val) := root ▸ r
    constructor
    · unfold energy; rw [e1,e2]; apply conserved
    · simp [missing,e1,e2,mem_splice,inside,Nat.not_le_of_lt inside]
  have cmp := finite_quotient (energy G u) (energy G v) (fun _ => (1:ℝ)) (missing G u a)
    (fun _ => (1:ℝ)) (missing G v a) n (swap G h n u v sub core lip) (invol G h n u v sub core lip)
    (by norm_num) low (by rw [vac,constant_one]; norm_num) (by rw [vac,constant_one]; norm_num) k hk
  simp only [one_mul,erased,vac] at cmp
  unfold c defectSeries
  simp only [map_add,map_sub,mul_comm (G.Z weights u)⁻¹,mul_comm (G.Z weights v)⁻¹,cmp]
end
end WallLocal131
