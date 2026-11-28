import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace Bands34
variable {V : Type*} [DecidableEq V]
abbrev SetV (V : Type*) := Finset V
def toggle (r e : SetV V) := (r \ e) ∪ (e \ r)
theorem weight_degree (r e : SetV V) (he : e.card=2) :
    2+(toggle r e).card = r.card+2*(2-(e∩r).card) := by
  have dis : Disjoint (r \ e) (e \ r) := Finset.disjoint_left.mpr (by
    intro x hx hy
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_sdiff.mp hx).1)
  simp only [toggle,Finset.card_union_of_disjoint dis]
  have a:=Finset.card_inter_add_card_sdiff r e
  have b:=Finset.card_inter_add_card_sdiff e r
  rw [Finset.inter_comm r e] at a
  omega
def lower (e : SetV V) (f : SetV V → ℝ) (r : SetV V) :=
  if e⊆r then f (r \ e) else 0
def liftEdge (t : ℝ) (e : SetV V) (f : SetV V → ℝ) (r : SetV V) :=
  f r + t^(2-(e∩r).card)*f (toggle r e)
theorem zero_gate (e r : SetV V) (he : e.card=2) (f : SetV V → ℝ) :
    liftEdge 0 e f r = f r + lower e f r := by
  by_cases sub : e⊆r
  · have h := Finset.inter_eq_left.mpr sub
    simp [liftEdge,lower,sub,h,he,toggle,Finset.sdiff_eq_empty_iff_subset.mpr sub]
  · have hc : (e∩r).card < e.card := Finset.card_lt_card (by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left _ _,?_⟩
      intro hh
      exact sub (Finset.inter_eq_left.mp hh))
    have hn : 2-(e∩r).card ≠0 := by omega
    simp [liftEdge,lower,sub,zero_pow hn]
theorem nilpotent (e : SetV V) (he : e.Nonempty) (f : SetV V → ℝ) : lower e (lower e f)=0 := by
  funext r
  by_cases h : e⊆r
  · have hn : ¬e⊆r\e := by
      obtain ⟨i,hi⟩ := he
      exact fun h' => (Finset.mem_sdiff.mp (h' hi)).2 hi
    simp [lower,h,hn]
  · simp [lower,h]
def gate (s : ℝ) (e : SetV V) (f : SetV V → ℝ) (r : SetV V) :=
  f r + s * lower e f r
theorem undo (s : ℝ) (e : SetV V) (he : e.Nonempty) (f : SetV V → ℝ) :
    gate (-s) e (gate s e f)=f := by
  funext r
  by_cases h : e⊆r
  · have hn : ¬e⊆r\e := by
      obtain ⟨i,hi⟩ := he
      exact fun h' => (Finset.mem_sdiff.mp (h' hi)).2 hi
    simp [gate,lower,h,hn]
  · simp [gate,lower,h]
def vacuum (s : SetV V) : ℝ := if s=∅ then 1 else 0
def walk (x : ℝ) : List (SetV V) → SetV V → ℝ
  | [] => vacuum
  | e::es => gate x e (walk x es)
def matchings : List (SetV V) → SetV V → ℕ
  | [],s => if s=∅ then 1 else 0
  | e::es,s => matchings es s+(if e⊆s then matchings es (s\e) else 0)
theorem signed_matchings (x : ℝ) (es : List (SetV V)) (s : SetV V)
    (h : ∀ e∈es, e.card=2) :
    walk x es s = x^(s.card/2)*(matchings es s : ℝ) := by
  induction es generalizing s with
  | nil => by_cases hs : s=∅ <;> simp [walk,vacuum,matchings,hs]
  | cons e es ih =>
    have he := h e (List.mem_cons_self _ _)
    have rest := fun a ha => h a (List.mem_cons_of_mem _ ha)
    by_cases sub : e⊆s
    · have cd := Finset.card_sdiff sub
      have le := Finset.card_le_card sub
      have n : s.card/2=(s\e).card/2+1 := by omega
      simp only [walk,gate,lower,if_pos sub,matchings,Nat.cast_add,ih _ rest]
      rw [n,pow_succ]
      ring
    · simp [walk,gate,lower,matchings,sub,ih s rest]
def scale (t : ℝ) (f : SetV V → ℝ) (r : SetV V) := t^(r.card/2)*f r
def plain (t : ℝ) (e : SetV V) (f : SetV V → ℝ) (r : SetV V) := f r+t*f (toggle r e)
theorem scaled_edge (t : ℝ) (e : SetV V) (he : e.card=2) (f : SetV V → ℝ) :
    scale t (liftEdge t e f) = plain t e (scale t f) := by
  funext r
  have deg := weight_degree r e he
  have d : r.card/2+(2-(e∩r).card) = 1+(toggle r e).card/2 := by omega
  simp only [scale,plain,liftEdge,mul_add,←mul_assoc,←pow_add,d]
  rw [pow_add,pow_one]
theorem scaled_layer (t : ℝ) (es : List (SetV V)) (f : SetV V → ℝ)
    (h : ∀ e∈es,e.card=2) :
    scale t (es.foldr (liftEdge t) f)=es.foldr (plain t) (scale t f) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.foldr_cons,scaled_edge _ _ (h e (List.mem_cons_self _ _)),
      ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]
theorem invert_zero_layer (s : ℝ) (es : List (SetV V)) (f : SetV V → ℝ)
    (h : ∀ e∈es,e.Nonempty) :
    es.reverse.foldr (gate (-s)) (es.foldr (gate s) f)=f := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.reverse_cons,List.foldr_append,List.foldr_cons,List.foldr_nil]
    rw [undo s e (h e (List.mem_cons_self _ _)), ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]
end Bands34


