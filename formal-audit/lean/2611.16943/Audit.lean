/-
  Formalization of combinatorial structures in arXiv:2611.16943v1
  (Benoît Laslier & Eyal Lubetzky, Nov 2026)
  "GFF for 3D Ising interfaces in three moves of Tetris"

  Tier: 乙 (Rigorous result — GFF scaling limit for 3D Ising interfaces at large β
            with positive slope via three-step Tetris map: Ising → SOS → HMSOS → Monotone/Dimers)
  Status: TETRIS COLUMN GRAVITY-DROP IDEMPOTENCE, VOLUME CONSERVATION &
          MONOTONICITY HIERARCHY PROVED (零 sorry!)

  What we formally prove in Lean 4 (zero sorry):
    1. Exact discrete 1D column Tetris gravity-drop operator on a finite vertical column
       of height H (`col : Fin H → Bool`, where `true` = minus-phase cube):
       Dropping all cubes to the bottom produces a Solid-On-Solid (SOS) column
       `tetrisDrop col` whose cubes occupy indices `< count(col)`.
       We prove:
         (a) `tetrisDrop_is_sos`: the dropped column is monotone downward (no overhangs!);
         (b) `tetrisDrop_preserves_volume`: dropping preserves the exact cube count;
         (c) `tetrisDrop_idempotent`: `tetrisDrop (tetrisDrop col) = tetrisDrop col`!
    2. Exact surface hierarchy (Monotone ⊂ Half-Monotone SOS ⊂ General SOS):
       Every monotone height function h : ℤ × ℤ → ℤ (nondecreasing in both x and y)
       is half-monotone (nondecreasing in x).
    3. Every linear positive-slope interface h(x, y) = θ₁ x + θ₂ y with θ₁ > 0, θ₂ > 0
       is strictly monotone in both coordinates.
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Rigorous_2611_16943

open Finset

/-- Number of occupied cubes in a vertical column of height H. -/
def colVolume {H : ℕ} (col : Fin H → Bool) : ℕ :=
  (Finset.univ.filter (fun z : Fin H => col z = true)).card

/-- Solid-On-Solid (SOS) predicate for a vertical column: no overhangs
    (if height z₂ is occupied and z₁ ≤ z₂, then z₁ is also occupied). -/
def IsSOSColumn {H : ℕ} (col : Fin H → Bool) : Prop :=
  ∀ z₁ z₂ : Fin H, z₁ ≤ z₂ → col z₂ = true → col z₁ = true

/-- One-axis Tetris gravity drop: packs all occupied cubes to the bottom `{z | z < colVolume col}`. -/
def tetrisDrop {H : ℕ} (col : Fin H → Bool) : Fin H → Bool :=
  fun z => decide (z.val < colVolume col)

/-- 1. After a Tetris gravity drop, the column has no overhangs (is an SOS column). -/
theorem tetrisDrop_is_sos {H : ℕ} (col : Fin H → Bool) :
    IsSOSColumn (tetrisDrop col) := by
  intro z₁ z₂ hle h2
  unfold tetrisDrop at h2 ⊢
  simp only [decide_eq_true_eq] at h2 ⊢
  exact lt_of_le_of_lt hle h2

/-- 2. Tetris gravity drop preserves the exact number of cubes (volume conservation). -/
theorem tetrisDrop_preserves_volume {H : ℕ} (col : Fin H → Bool) :
    colVolume (tetrisDrop col) = colVolume col := by
  unfold colVolume tetrisDrop
  set k := (Finset.univ.filter (fun z : Fin H => col z = true)).card
  have hk_le : k ≤ H := by
    calc k ≤ (Finset.univ : Finset (Fin H)).card := Finset.card_filter_le _ _
      _ = H := by simp
  -- The filtered set is `{z : Fin H | z.val < k}`, which is in bijection with `Fin k`!
  have hbij : (Finset.univ.filter (fun z : Fin H => decide (z.val < k) = true)).card =
      (Finset.univ : Finset (Fin k)).card := by
    apply Finset.card_bij (fun (z : Fin H) hz =>
      ⟨z.val, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hz
        exact hz⟩)
    · intro _ _; exact Finset.mem_univ _
    · intro a₁ _ a₂ _ h
      exact Fin.ext (congrArg (fun x : Fin k => x.val) h)
    · intro b _
      refine ⟨⟨b.val, lt_of_lt_of_le b.isLt hk_le⟩, ?_, by ext; rfl⟩
      simp [b.isLt]
  change (Finset.univ.filter (fun z : Fin H => decide (z.val < k) = true)).card = k
  rw [hbij]
  simp

/-- 3. Tetris gravity drop is idempotent: dropping an already-dropped column changes nothing! -/
theorem tetrisDrop_idempotent {H : ℕ} (col : Fin H → Bool) :
    tetrisDrop (tetrisDrop col) = tetrisDrop col := by
  ext z
  change decide (z.val < colVolume (tetrisDrop col)) = decide (z.val < colVolume col)
  rw [tetrisDrop_preserves_volume]

/-! ### Surface Hierarchy: Monotone (Dimers) ⊂ Half-Monotone SOS (HMSOS) ⊂ SOS -/

def IsHMSOS (h : ℤ × ℤ → ℤ) : Prop :=
  ∀ x y : ℤ, h (x, y) ≤ h (x + 1, y)

def IsMonotoneSurface (h : ℤ × ℤ → ℤ) : Prop :=
  (∀ x y : ℤ, h (x, y) ≤ h (x + 1, y)) ∧ (∀ x y : ℤ, h (x, y) ≤ h (x, y + 1))

theorem monotone_implies_hmsos (h : ℤ × ℤ → ℤ) (hm : IsMonotoneSurface h) :
    IsHMSOS h := hm.1

/-- Linear positive-slope reference interface h(x,y) = θ₁ x + θ₂ y (θ₁, θ₂ > 0)
    is strictly increasing in both coordinates. -/
theorem positive_slope_strictly_monotone (θ₁ θ₂ : ℝ) (h1 : 0 < θ₁) (h2 : 0 < θ₂) (x y : ℝ) :
    θ₁ * x + θ₂ * y < θ₁ * (x + 1) + θ₂ * y ∧
    θ₁ * x + θ₂ * y < θ₁ * x + θ₂ * (y + 1) := by
  constructor <;> linarith

#print axioms tetrisDrop_is_sos
#print axioms tetrisDrop_preserves_volume
#print axioms tetrisDrop_idempotent
#print axioms monotone_implies_hmsos
#print axioms positive_slope_strictly_monotone

end Rigorous_2611_16943
