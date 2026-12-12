import Bridge151Centers
open scoped BigOperators
open Finset Tile148
noncomputable section
namespace Bridge151
variable {I : Type*} [Fintype I] [DecidableEq I] {m r : ℕ}

abbrev Color (r : ℕ) := Fin (r+1) × Fin (r+1) × Fin (r+1)
def near (r a b : ℕ) := a ≤ b+r ∧ b ≤ a+r
def close (p : I → ℕ × ℕ) (r : ℕ) (i j : Slab m I) :=
  near r i.1.val j.1.val ∧ near r (p i.2).1 (p j.2).1 ∧ near r (p i.2).2 (p j.2).2
def residue (r n : ℕ) : Fin (r+1) := ⟨n%(r+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
def color (p : I → ℕ × ℕ) (r : ℕ) (i : Slab m I) : Color r :=
  (residue r i.1.val,residue r (p i.2).1,residue r (p i.2).2)
def centers (p : I → ℕ × ℕ) (D : Finset (Slab m I)) (c : Color r) :=
  D.filter (fun i => color p r i=c)

theorem number (r : ℕ) : Fintype.card (Color r)=(r+1)^3 := by
  simp only [Color,Fintype.card_prod,Fintype.card_fin]; ring

theorem coordinate {a b : ℕ} (d : near r a b) (e : residue r a=residue r b) : a=b := by
  have eq : a%(r+1)=b%(r+1) := congrArg Fin.val e
  have u := Nat.mod_add_div a (r+1)
  have v := Nat.mod_add_div b (r+1)
  unfold near at d
  rcases lt_trichotomy (a/(r+1)) (b/(r+1)) with h|h|h
  · have k := Nat.mul_le_mul_left (r+1) h
    rw [Nat.mul_succ] at k
    omega
  · rw [h] at u
    omega
  · have k := Nat.mul_le_mul_left (r+1) h
    rw [Nat.mul_succ] at k
    omega

variable {p : I → ℕ × ℕ}

theorem distinct (inj : Function.Injective p) {i j : Slab m I} (d : close p r i j)
    (same : color p r i=color p r j) : i=j := by
  obtain ⟨a,b,c⟩ := d
  obtain ⟨x,y,z⟩ := (show residue r i.1.val = residue r j.1.val ∧
    residue r (p i.2).1=residue r (p j.2).1 ∧
    residue r (p i.2).2=residue r (p j.2).2 by simpa [color] using same)
  exact Prod.ext (Fin.ext (coordinate a x)) (inj (Prod.ext (coordinate b y) (coordinate c z)))

def adjacency (p : I → ℕ × ℕ) (E : Finset (I × I)) :=
  ∀ e ∈ E, e.1 ≠ e.2 ∧ near 1 (p e.1).1 (p e.2).1 ∧ near 1 (p e.1).2 (p e.2).2

theorem colors_horizontal (inj : Function.Injective p) (hr : 1≤r)
    {E : Finset (I × I)} (he : adjacency p E)
    (D : Finset (Slab m I)) (c : Color r) : horizontal E (centers p D c) := by
  intro k e a i j
  obtain ⟨ne,b,d⟩ := he e a
  have h := ((mem_filter.mp i).2).trans (mem_filter.mp j).2.symm
  have l : close p r (k,e.1) (k,e.2) := by
    unfold near at b d
    simp only [close,near]
    omega
  exact ne (congrArg Prod.snd (distinct inj l h))

theorem colors_vertical (inj : Function.Injective p) (hr : 1≤r)
    (D : Finset (Slab m I)) (c : Color r) : vertical (centers p D c) := by
  intro k l i h a b
  have t := ((mem_filter.mp a).2).trans (mem_filter.mp b).2.symm
  have d : close p r (k,i) (l,i) := by
    simp only [close,near]
    omega
  have u : k=l := congrArg Prod.fst (distinct inj d t)
  omega

def Local (p : I → ℕ × ℕ) (r : ℕ) (D : Finset (Slab m I))
    (g : Config (Slab m I) → Slab m I → ℝ) :=
  ∀ i ∈ D, ∀ x y, (∀ j, j ≠ i → close p r i j → x j=y j) → g x i=g y i

theorem colors_external (inj : Function.Injective p) (D : Finset (Slab m I)) (c : Color r)
    {g : Config (Slab m I) → Slab m I → ℝ} (h : Local p r D g) :
    External (centers p D c) (fun x i => g x i.val) := by
  intro x y z
  funext i
  obtain ⟨u,v⟩ := mem_filter.mp i.property
  apply h i.val u
  intro j ne d
  apply z
  intro hj
  exact ne (distinct inj d (v.trans (mem_filter.mp hj).2.symm)).symm

theorem count (p : I → ℕ × ℕ) (D : Finset (Slab m I)) (r : ℕ) :
    (∑ c : Color r, (centers p D c).card) = D.card := by
  simp only [centers,card_filter]
  rw [sum_comm]
  simp

#print axioms distinct
#print axioms colors_horizontal
#print axioms colors_vertical
#print axioms colors_external
#print axioms count
end Bridge151
