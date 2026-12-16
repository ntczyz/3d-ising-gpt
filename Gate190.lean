import Edges190

/-! A single word of deterministic FK updates. The two letters that
force a bit and the one which tests connectivity have weights t,q,tq. -/
namespace Gate190
open Cluster190 Edges190 Finset
open scoped BigOperators
open Classical
noncomputable section

inductive Letter | bond | shut | test
deriving DecidableEq
open Letter

def hot : Letter → ℕ
  | bond => 1
  | shut => 0
  | test => 1
def cold : Letter → ℕ
  | bond => 0
  | shut => 1
  | test => 1

def weight (t q : ℝ) (c : Letter) := t^hot c*q^cold c
def dual : Letter → Letter
  | bond => shut
  | shut => bond
  | test => test

theorem normalization (t q : ℝ) (h : t+q+t*q=1) :
    weight t q bond + weight t q shut + weight t q test=1 := by
  simpa [weight,hot,cold] using h

theorem transpose (t q : ℝ) (c : Letter) : weight q t (dual c)=weight t q c := by
  cases c <;> simp [weight,hot,cold,dual,mul_comm]

def admitBit (c : Letter) (connected : Prop) :=
  c=bond ∨ (c=test ∧ connected)

theorem gate_value (t q : ℝ) (c : Prop) :
    weight t q bond+(if admitBit test c then weight t q test else 0)=gate t q c := by
  by_cases h : c <;> simp [gate,weight,hot,cold,admitBit,h]

theorem bit_dual (c : Letter) (z : Prop) :
    admitBit (dual c) (¬z) ↔ ¬admitBit c z := by
  cases c <;> simp [admitBit,dual]

variable {E V : Type*} [DecidableEq E]
def update (B : V → V → Prop) (e : E → V × V) (S : Finset E) (i : E) (c : Letter) :=
  let R := S.erase i
  if admitBit c (joins (relation B e R) (e i).1 (e i).2) then insert i R else R

def run (B : V → V → Prop) (e : E → V × V) :
    List (E × Letter) → Finset E → Finset E
  | [], S => S
  | (i,c)::a, S => run B e a (update B e S i c)

variable {B D : V → V → Prop} {S T : Finset E} (e : E → V × V)

theorem refines (h : ∀ x y, B x y → D x y) (s : S ⊆ T) :
    ∀ x y, relation B e S x y → relation D e T x y := by
  rintro x y (b|⟨i,u,r⟩)
  · exact Or.inl (h _ _ b)
  · exact Or.inr ⟨i,s u,r⟩

theorem monotone_update (h : ∀ x y, B x y → D x y) (s : S ⊆ T)
    (i : E) (c : Letter) : update B e S i c ⊆ update D e T i c := by
  have u := Finset.erase_subset_erase i s
  have b : admitBit c (joins (relation B e (S.erase i)) (e i).1 (e i).2) →
      admitBit c (joins (relation D e (T.erase i)) (e i).1 (e i).2) := by
    rintro (a|⟨a,r⟩)
    · exact Or.inl a
    · exact Or.inr ⟨a,joins_mono (refines e h u) _ _ r⟩
  dsimp only [update]
  split
  · rename_i a
    rw [if_pos (b a)]
    exact insert_subset_insert i u
  · split
    · exact u.trans (subset_insert _ _)
    · exact u

theorem monotone_word (h : ∀ x y, B x y → D x y) (w : List (E × Letter)) (s : S ⊆ T) :
    run B e w S ⊆ run D e w T := by
  induction w generalizing S T with
  | nil => exact s
  | cons p w ih =>
    rcases p with ⟨i,c⟩
    rw [run,run]
    exact ih (monotone_update e h s i c)

theorem event_order (h : ∀ x y, B x y → D x y) (w : List (E × Letter))
    (s : S ⊆ T) (F : (V → Bool) → ℝ) :
    good (relation B e (run B e w S)) F → good (relation D e (run D e w T)) F :=
  good_mono (refines e h (monotone_word e h w s)) F

def A (w : List Letter) := (w.map hot).sum
def Z (w : List Letter) := (w.map cold).sum

theorem monomial (t q : ℝ) (w : List Letter) :
    (w.map (weight t q)).prod=t^(A w)*q^(Z w) := by
  induction w with
  | nil => simp [A,Z]
  | cons c w h =>
    unfold A Z at *
    simp only [List.map_cons,List.prod_cons,List.sum_cons,pow_add,h,weight]
    ring

theorem two_costs (w : List Letter)
    (u : ∃ i ∈ w, i ≠ shut) (v : ∃ i ∈ w, i ≠ bond) : 1≤A w ∧ 1≤Z w := by
  obtain ⟨i,r,s⟩ := u
  obtain ⟨j,p,t⟩ := v
  have help (f : Letter → ℕ) (x : Letter) (hx : x∈w) :
      f x ≤ (w.map f).sum := by
    clear r p
    induction w with
    | nil => contradiction
    | cons y w ih =>
      rw [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp hx with h|h
      · subst y; omega
      · exact (ih h).trans (Nat.le_add_left _ _)
  constructor
  · exact le_trans (by cases i <;> simp_all [hot] : 1≤hot i) (help hot i r)
  · exact le_trans (by cases j <;> simp_all [cold] : 1≤cold j) (help cold j p)

theorem delayed (l : List (List Letter))
    (live : ∀ w∈l, (∃ i ∈ w, i ≠ shut) ∧ (∃ i ∈ w, i ≠ bond)) :
    l.length≤A l.join ∧ l.length≤Z l.join := by
  induction l with
  | nil => simp
  | cons w l ih =>
    have b := live w (by simp)
    have c := two_costs w b.1 b.2
    have d := ih (fun z hz => live z (List.mem_cons_of_mem _ hz))
    unfold A Z at *
    simp only [List.join_cons,List.length_cons,List.map_append,List.sum_append]
    omega

#print axioms normalization
#print axioms transpose
#print axioms bit_dual
#print axioms gate_value
#print axioms refines
#print axioms monotone_update
#print axioms monotone_word
#print axioms event_order
#print axioms monomial
#print axioms two_costs
#print axioms delayed
end
end Gate190
