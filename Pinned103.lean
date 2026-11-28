import StrictOdds103

namespace Pinned103
open Sparse57 (Point)
open Incident102 (Edge tip sign)
open FourFunctions102
open PathEnergy103 (draw cubicCell)
open BigOperators
noncomputable section

theorem draw_lattice (n : ℕ) (s t : Cube n) (a b : Bool) (i : Fin (n+1)) :
    draw n (join n s t) (a||b) i = (draw n s a i || draw n t b i) ∧
    draw n (meet n s t) (a&&b) i = (draw n s a i && draw n t b i) := by
  induction n generalizing a b with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    induction i using Fin.lastCases with
    | last => simp [draw]
    | cast i => simpa only [draw,Fin.lastCases_castSucc] using ih s.2 t.2 s.1 t.1 i

abbrev label := Bool ⊕ ℕ
def external (m : ℕ) (ref : Point → label) (x : Cube m) (p : Point) :=
  match ref p with
  | .inl b => b
  | .inr j => read m x j

def bit (r m : ℕ) (ref : Point → label) (x : Cube (m+2)) (s : Cube (r+3)) (p : Point) :=
  match Condition103.lookup r p with
  | none => external m ref x.2.2 p
  | some i => draw (r+3) s x.2.1 i

theorem bit_lattice (r m : ℕ) (ref : Point → label) (x y : Cube (m+2)) (s t : Cube (r+3)) (p : Point) :
    bit r m ref (join _ x y) (join _ s t) p = (bit r m ref x s p || bit r m ref y t p) ∧
    bit r m ref (meet _ x y) (meet _ s t) p = (bit r m ref x s p && bit r m ref y t p) := by
  cases h : Condition103.lookup r p with
  | some i => simpa only [bit,h] using draw_lattice (r+3) s t x.2.1 y.2.1 i
  | none =>
    cases v : ref p with
    | inl b => cases b <;> simp [bit,h,external,v]
    | inr j => exact ⟨by simp [bit,h,external,v,join,read_join],
        by simp [bit,h,external,v,meet,read_meet]⟩

def energy (r m : ℕ) (ref : Point → label) (E : Finset Edge) (x : Cube (m+2)) (s : Cube (r+3)) :=
  E.sum (fun e => sign (bit r m ref x s e.1)*sign (bit r m ref x s (tip e)))

theorem energy_lattice (r m : ℕ) (ref : Point → label) (E : Finset Edge) (x y : Cube (m+2))
    (s t : Cube (r+3)) :
    energy r m ref E x s + energy r m ref E y t ≤
      energy r m ref E (join _ x y) (join _ s t) + energy r m ref E (meet _ x y) (meet _ s t) := by
  simp only [energy,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  obtain ⟨h1,h2⟩ := bit_lattice r m ref x y s t e.1
  obtain ⟨h3,h4⟩ := bit_lattice r m ref x y s t (tip e)
  rw [h1,h2,h3,h4]
  cases bit r m ref x s e.1 <;> cases bit r m ref y t e.1 <;>
    cases bit r m ref x s (tip e) <;> cases bit r m ref y t (tip e) <;> norm_num [sign]

def raw (r m : ℕ) (ref : Point → label) (E : Finset Edge) (K : ℝ) (x : Cube (m+2)) (s : Cube (r+3)) :=
  if draw (r+3) s x.2.1 0=x.1 then Real.exp (K*energy r m ref E x s) else 0

theorem raw_pos (r m : ℕ) (ref : Point → label) (E : Finset Edge) (K : ℝ) (x : Cube (m+2)) (s : Cube (r+3)) :
    0≤raw r m ref E K x s := by unfold raw; split_ifs <;> positivity

theorem raw_lattice (r m : ℕ) (ref : Point → label) (E : Finset Edge) (K : ℝ) (hk : 0≤K)
    (x y : Cube (m+2)) (s t : Cube (r+3)) :
    raw r m ref E K x s * raw r m ref E K y t ≤
      raw r m ref E K (join _ x y) (join _ s t) * raw r m ref E K (meet _ x y) (meet _ s t) := by
  have pos := mul_nonneg (raw_pos r m ref E K (join _ x y) (join _ s t))
    (raw_pos r m ref E K (meet _ x y) (meet _ s t))
  by_cases hs : draw (r+3) s x.2.1 0=x.1
  · by_cases ht : draw (r+3) t y.2.1 0=y.1
    · obtain ⟨j,v⟩ := draw_lattice (r+3) s t x.2.1 y.2.1 0
      rw [hs,ht] at j v
      simp only [raw,if_pos hs,if_pos ht,join,meet] at *
      rw [if_pos j,if_pos v,←Real.exp_add,←Real.exp_add,Real.exp_le_exp,←mul_add,←mul_add]
      exact mul_le_mul_of_nonneg_left (energy_lattice r m ref E x y s t) hk
    · simpa only [raw,if_neg ht,mul_zero] using pos
  · simpa only [raw,if_neg hs,zero_mul] using pos

theorem true_cell (r m : ℕ) (ref : Point → label) (E : Finset Edge) (K : ℝ) (x : Cube (m+2)) :
    cubicCell r E (external m ref x.2.2) K x.1 x.2.1=total (r+3) (raw r m ref E K x) := by
  unfold cubicCell
  apply congrArg (total (r+3))
  funext s
  have atPoint (p : Point) :
      Condition103.spin (Condition103.lookup r) (external m ref x.2.2) (draw (r+3) s x.2.1) p =
      sign (bit r m ref x s p) := by
    cases h : Condition103.lookup r p <;> simp [Condition103.spin,bit,h]
  simp only [raw,energy,atPoint]

theorem marginal_lattice (r m : ℕ) (ref : Point → label) (E : Finset Edge) (K : ℝ) (hk : 0≤K) :
    Lattice (m+2) (fun x => cubicCell r E (external m ref x.2.2) K x.1 x.2.1) := by
  intro x y
  simp only [true_cell]
  exact four _ _ _ _ _ (fun s => ⟨raw_pos _ _ _ _ _ _ _,raw_pos _ _ _ _ _ _ _,
    raw_pos _ _ _ _ _ _ _,raw_pos _ _ _ _ _ _ _⟩) (raw_lattice r m ref E K hk x y)

def mass (r m : ℕ) (ref : Point → label) (E : Finset Edge) (K : ℝ) (a b : Bool) :=
  total m (fun s => cubicCell r E (external m ref s) K a b)

theorem odds (r m : ℕ) (hr : 1≤r) (ref : Point → label) (E : Finset Edge)
    (mem : ∀ i, PathEnergy103.edge r i∈E) (K : ℝ) (hk : 0<K) :
    let W := mass r m ref E K
    (1+StrictOdds103.delta K (r+3))*W false true*W true false ≤ W true true*W false false :=
  StrictOdds103.outside_elimination r m hr E mem (external m ref) K hk (marginal_lattice _ _ _ _ _ hk.le)

theorem strict (r m : ℕ) (hr : 1≤r) (ref : Point → label) (E : Finset Edge)
    (mem : ∀ i, PathEnergy103.edge r i∈E) (K : ℝ) (hk : 0<K) :
    let W := mass r m ref E K
    W false true*W true false < W true true*W false false := by
  let W := mass r m ref E K
  have positive (a b) : 0<W a b :=
    StrictOdds103.positive_total m _ (StrictOdds103.constant m false)
      (StrictOdds103.cubic_positive r hr E mem _ K a b)
      (fun z => (StrictOdds103.cubic_positive r hr E mem _ K a b).le)
  have plus := mul_pos (StrictOdds103.delta_pos K hk (r+3)) (mul_pos (positive false true) (positive true false))
  have lower := odds r m hr ref E mem K hk
  change (1+StrictOdds103.delta K (r+3))*W false true*W true false ≤ W true true*W false false at lower
  change W false true*W true false < W true true*W false false
  linarith only [lower,plus]

end
end Pinned103


