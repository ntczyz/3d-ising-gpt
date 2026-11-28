import Mirror37
namespace Mirror37Reach
open Mirror37
abbrev Site := Nat × Nat
def Adj (a b : Site) : Prop :=
  (a.1=b.1 ∧ (a.2+1=b.2 ∨ b.2+1=a.2)) ∨
  (a.2=b.2 ∧ (a.1+1=b.1 ∨ b.1+1=a.1))
inductive Walk (safe : Site → Prop) : Site → Site → Prop
  | stay (s : Site) (h : safe s) : Walk safe s s
  | edge (a b : Site) (h : Adj a b) (ha : safe a) (hb : safe b) : Walk safe a b
  | join {a b c : Site} : Walk safe a b → Walk safe b c → Walk safe a c

theorem reverse {safe : Site → Prop} {a b} (w : Walk safe a b) : Walk safe b a := by
  induction w with
  | stay s h => exact .stay s h
  | edge u v h hu hv =>
    apply Walk.edge v u _ hv hu
    rcases h with ⟨e,t⟩|⟨e,t⟩
    · exact Or.inl ⟨e.symm,t.symm⟩
    · exact Or.inr ⟨e.symm,t.symm⟩
  | join _ _ h k => exact .join k h

theorem line {safe : Site → Prop} (F : Nat → Site) (n : Nat) (h : ∀ j<n, safe (F j))
    (step : ∀ j, Adj (F j) (F (j+1))) {i j : Nat} (hi : i<n) (hj : j<n) :
    Walk safe (F i) (F j) := by
  have toZero (u : Nat) (hu : u<n) : Walk safe (F 0) (F u) := by
    induction u with
    | zero => exact .stay _ (h _ hu)
    | succ k ih =>
      have hk : k<n := by omega
      exact .join (ih hk) (.edge _ _ (step k) (h k hk) (h _ hu))
  exact .join (reverse (toZero _ hi)) (toZero _ hj)

def good (H W r c : Nat) (p : Site) :=
  p.1<H ∧ p.2<W ∧ (p.1≠r ∨ (p.2≠c ∧ p.2≠c+1))

-- A rectangle with any two horizontally adjacent occupied vertices fenced off
-- is still connected: use an intact row and a column avoiding the two vertices.
theorem detour (H W r c : Nat) (hh : 2≤H) (hw : 3≤W)
    (p s : Site) (hp : good H W r c p) (hs : good H W r c s) :
    Walk (good H W r c) p s := by
  let a:=if r=0 then 1 else 0
  let b:=if c=0 then 2 else 0
  have ha : a<H ∧ a≠r := by dsimp [a]; split_ifs <;> omega
  have hb : b<W ∧ b≠c ∧ b≠c+1 := by by_cases hc:c=0 <;> simp [b,hc] <;> omega
  have row (u i j : Nat) (hu : u<H) (hne : u≠r) (hi : i<W) (hj : j<W) :
      Walk (good H W r c) (u,i) (u,j) := by
    apply line (fun k => (u,k)) W (fun k hk => ⟨hu,hk,Or.inl hne⟩) _ hi hj
    exact fun _ => Or.inl ⟨rfl,Or.inl rfl⟩
  have col (v i j : Nat) (hv : v<W) (hvc : v≠c ∧ v≠c+1) (hi : i<H) (hj : j<H) :
      Walk (good H W r c) (i,v) (j,v) := by
    apply line (fun k => (k,v)) H (fun k hk => ⟨hk,hv,Or.inr hvc⟩) _ hi hj
    exact fun _ => Or.inr ⟨rfl,Or.inl rfl⟩
  have hub (p : Site) (hp : good H W r c p) : Walk (good H W r c) p (a,b) := by
    obtain ⟨u,v⟩:=p
    obtain ⟨hu,hv,hg⟩:=hp
    rcases hg with h1|h2
    · exact .join (row _ _ _ hu h1 hv hb.1) (col _ _ _ hb.1 hb.2 hu ha.1)
    · exact .join (col _ _ _ hv h2 hu ha.1) (row _ _ _ ha.1 ha.2 hv hb.1)
  exact .join (hub p hp) (reverse (hub s hs))

-- At uniform mirror parity, horizontal edge gates contribute a positive term
-- for every chosen edge subset. The bitwise boundary is its physical source.
def layer (a b : ℝ) : List (Nat × Bool) → Nat → ℝ
  | [],s => if s=0 then 1 else 0
  | (e,_)::l,s => a*layer a b l s + b*layer a b l (s ^^^ e)
def branch (a b : ℝ) : List (Nat × Bool) → Nat → ℝ
  | [],s => if s=0 then 1 else 0
  | (e,p)::l,s => if p then b*branch a b l (s ^^^ e) else a*branch a b l s

theorem nonneg_layer (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (l : List (Nat × Bool)) :
    ∀ s, 0≤layer a b l s := by
  induction l with
  | nil => intro s; simp [layer]; split_ifs <;> norm_num
  | cons z l ih =>
    intro s
    obtain ⟨e,_p⟩:=z
    exact add_nonneg (mul_nonneg ha (ih _)) (mul_nonneg hb (ih _))
theorem branch_le (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (l : List (Nat × Bool)) :
    ∀ s, branch a b l s≤layer a b l s := by
  induction l with
  | nil => intro s; exact le_rfl
  | cons z l ih =>
    obtain ⟨e,p⟩:=z
    intro s
    have za:=mul_nonneg ha (nonneg_layer a b ha hb l s)
    have zb:=mul_nonneg hb (nonneg_layer a b ha hb l (s ^^^ e))
    cases p <;> simp only [layer,branch,Bool.false_eq_true,if_false,if_true]
    · exact le_trans (mul_le_mul_of_nonneg_left (ih _) ha) (le_add_of_nonneg_right zb)
    · exact le_trans (mul_le_mul_of_nonneg_left (ih _) hb) (le_add_of_nonneg_left za)
end Mirror37Reach


