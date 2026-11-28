import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OctaBins28
abbrev P := ℤ × ℤ × ℤ
def layer (a b : ℤ) (p : P) := a*p.1+b*p.2.1+p.2.2

-- No arbitrary injection is assumed: one coordinate plus the second layer
-- label recovers the other two coordinates on the first (actual diagonal) layer.
theorem slanted_strip (s : Finset P) (a b A B c xmin xmax lo hi : ℤ)
    (diff : B≠b)
    (fixed : ∀ p∈s, layer a b p=c)
    (xlim : ∀ p∈s, xmin≤p.1 ∧ p.1≤xmax)
    (slab : ∀ p∈s, lo≤layer A B p ∧ layer A B p<hi) :
    s.card ≤ (xmax+1-xmin).toNat*(hi-lo).toNat := by
  let U := (Finset.Icc xmin xmax).product (Finset.Ico lo hi)
  let f (p : P) := (p.1,layer A B p)
  have into (p) (hp : p∈s) : f p ∈ U := by
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (xlim p hp), Finset.mem_Ico.mpr (slab p hp)⟩
  have inj (p) (hp : p∈s) (q) (hq : q∈s) (eq : f p=f q) : p=q := by
    have ex : p.1=q.1 := congrArg (fun w : ℤ × ℤ => w.1) eq
    have ev : layer A B p=layer A B q := congrArg (fun w : ℤ × ℤ => w.2) eq
    have e0 := (fixed p hp).trans (fixed q hq).symm
    unfold layer at ev e0
    rw [ex] at ev e0
    have prod : (B-b)*(p.2.1-q.2.1)=0 := by linarith only [ev,e0]
    have ey := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr diff))
    rw [ey] at e0
    exact Prod.ext ex (Prod.ext ey (by linarith))
  have h := Finset.card_le_card_of_inj_on f into inj
  change s.card ≤ ((Finset.Icc xmin xmax) ×ˢ (Finset.Ico lo hi)).card at h
  rwa [Finset.card_product,Int.card_Icc,Int.card_Ico] at h

theorem cubic_width (k : ℕ) : (k+2)^3-(k+1)^3 ≤ 7*(k+1)^2 := by
  have he : (k+2)^3=(k+1)^3+(3*k^2+9*k+7) := by ring
  rw [he,Nat.add_sub_cancel_left]
  nlinarith

-- The sign selects one of two sides of the distance band; scale can, for
-- example, be 100 if one unit of available radius consumes 100 layer units.
theorem signed_bin (s : Finset P) (a b A B c t : ℤ) (R k scale : ℕ)
    (hr : 1≤R) (diff : B≠b) (fixed : ∀ p∈s, layer a b p=c)
    (xlim : ∀ p∈s, -(3*(R:ℤ))≤p.1 ∧ p.1≤3*R)
    (slab : ∀ p∈s, t+scale*((k+1:ℕ)^3:ℕ)≤layer A B p ∧
      layer A B p<t+scale*((k+2:ℕ)^3:ℕ)) :
    s.card ≤ 49*scale*R*(k+1)^2 := by
  have h := slanted_strip s a b A B c _ _ _ _ diff fixed xlim slab
  have hx : (3*(R:ℤ)+1 - -(3*(R:ℤ))).toNat≤7*R := by
    have ex : 3*(R:ℤ)+1 - -(3*(R:ℤ))=↑(6*R+1:ℕ) := by push_cast; ring
    rw [ex,Int.toNat_ofNat]; omega
  have dd : (k+2)^3≥(k+1)^3 := by
    have he : (k+2)^3=(k+1)^3+(3*k^2+9*k+7) := by ring
    omega
  have ht : (t+scale*((k+2:ℕ)^3:ℕ)-(t+scale*((k+1:ℕ)^3:ℕ))).toNat
      = scale*((k+2)^3-(k+1)^3) := by
    have e : t+scale*((k+2:ℕ)^3:ℕ)-(t+scale*((k+1:ℕ)^3:ℕ)) = ↑(scale*((k+2)^3-(k+1)^3):ℕ) := by
      push_cast [Nat.cast_sub dd]; ring
    rw [e,Int.toNat_ofNat]
  rw [ht] at h
  have hc := Nat.mul_le_mul hx (Nat.mul_le_mul_left scale (cubic_width k))
  calc
    _ ≤ _ := h.trans hc
    _ = _ := by ring
def swap (p : P) : P := (p.2.1,p.1,p.2.2)
theorem swap_layer (a b : ℤ) (p : P) : layer b a (swap p)=layer a b p := by
  unfold layer swap
  simp
  ring

theorem signed_bin_any (s : Finset P) (a b A B c t : ℤ) (R k scale : ℕ)
    (hr : 1≤R) (diff : A≠a ∨ B≠b) (fixed : ∀ p∈s, layer a b p=c)
    (lims : ∀ p∈s, (-(3*(R:ℤ))≤p.1 ∧ p.1≤3*R) ∧
      (-(3*(R:ℤ))≤p.2.1 ∧ p.2.1≤3*R))
    (slab : ∀ p∈s, t+scale*((k+1:ℕ)^3:ℕ)≤layer A B p ∧
      layer A B p<t+scale*((k+2:ℕ)^3:ℕ)) :
    s.card ≤ 49*scale*R*(k+1)^2 := by
  classical
  rcases diff with hx|hy
  · let ss := s.image swap
    have count := signed_bin ss b a B A c t R k scale hr hx
    have h := count (by
      intro p hp
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
      rw [swap_layer]; exact fixed v hv) (by
      intro p hp
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
      exact (lims v hv).2) (by
      intro p hp
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
      rw [swap_layer]; exact slab v hv)
    have card : ss.card=s.card := Finset.card_image_of_injOn (by
      intro v _ w _ he
      exact congrArg swap he)
    rwa [card] at h
  · exact signed_bin s a b A B c t R k scale hr hy fixed (fun p hp => (lims p hp).1) slab
end OctaBins28
