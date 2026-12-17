import Through214
import Cap214
namespace Boundary214
open Bridge202 Dirichlet202 Poisson202 Kernel202 Finset
noncomputable section

structure Roots where
  k : ℕ
  w : Fin k → ℝ
  z : Fin k → ℂ
  one : ∑ i,w i = 1
  pos : ∀ i ∈ univ,0 ≤ w i
  unit : ∀ i ∈ univ,Complex.abs (z i)=1

def Roots.Match (s : Roots) (u : ℕ → ℝ) (L : ℕ) :=
  ∀ i : ℕ, 1≤i → i≤L → moment univ s.w s.z i = u i

def Roots.field (s : Roots) (r : ℝ) := ∑ i,s.w i * P r (chord (s.z i))

def realises (u : ℕ → ℝ) (M : ℝ → ℝ) : Prop :=
  ∀ L : ℕ,∀ r : ℝ,0<r → r<1 → ∀ d : ℝ,0<d →
    ∃ s : Roots, s.Match u L ∧ |s.field r-M r|≤d

def meanB (u : ℕ → ℝ) (n : ℕ) := linearB u n/n
def upper (u : ℕ → ℝ) (n : ℕ) :=
  mass n+∑ j ∈ range n,weight ((j:ℝ)+1) n*u (j+1)
def window (u : ℕ → ℝ) (n : ℕ) (r : ℝ) :=
  1-(r^2)^n-2*∑ j∈range n,tap r n j*u (j+1)

theorem scaled (u : ℕ → ℝ) (n : ℕ) : (n:ℝ)*meanB u n=linearB u n := by
  by_cases hn : n=0
  · simp [hn,linearB]
  exact mul_div_cancel₀ _ (by exact_mod_cast hn : (n:ℝ)≠0)

theorem rootB (s : Roots) (u : ℕ → ℝ) (L n : ℕ) (h : s.Match u L) (l : n≤L) :
    B univ s.w s.z n=meanB u n := by
  by_cases hn : n=0
  · simp [hn,meanB,B,H]
  apply mul_left_cancel₀ (by exact_mod_cast hn : (n:ℝ)≠0)
  rw [size_linear _ _ _ s.unit s.one,scaled,linearB,linearB]
  congr 2
  apply sum_congr rfl
  intro i hi
  rw [h _ (by omega) (by have := mem_range.mp hi; omega)]

theorem rootU (s : Roots) (u : ℕ → ℝ) (L n : ℕ) (h : s.Match u L) (l : n≤L) :
    F univ s.w s.z n+mass n=upper u n := by
  rw [upper,F,add_comm]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [h _ (by omega) (by have := mem_range.mp hi; omega)]

theorem rootJ (s : Roots) (u : ℕ → ℝ) (L n : ℕ) (h : s.Match u L) (l : n≤L) (r : ℝ) :
    (∑ i,s.w i*radial n r (s.z i)) = window u n r := by
  rw [magBridge _ _ _ n r s.one s.unit,window]
  congr 2
  apply sum_congr rfl
  intro i hi
  rw [h _ (by omega) (by have := mem_range.mp hi; omega)]

theorem fromRoots (u : ℕ → ℝ) (M : ℝ → ℝ) (h : realises u M) :
    increments (meanB u) ∧ falls (upper u) (meanB u) := by
  constructor
  · intro n d t ht
    obtain ⟨s,e,_⟩ := h (n+d) (1/2) (by norm_num) (by norm_num) 1 (by norm_num)
    have v := mean_move _ _ _ n d t s.unit s.pos ht
    rwa [rootB s u _ _ e le_rfl,rootB s u _ n e (by omega),rootB s u _ d e (by omega)] at v
  · intro n hn
    obtain ⟨s,e,_⟩ := h (n+1) (1/2) (by norm_num) (by norm_num) 1 (by norm_num)
    rw [←rootU s u _ n e (by omega),←rootU s u _ (n+1) e le_rfl,
      ←rootB s u _ (n+1) e le_rfl,Nat.cast_add,Nat.cast_one]
    linarith only [difference _ _ _ n hn s.one s.unit,fall n (by exact_mod_cast hn)]

#print axioms scaled
#print axioms rootB
#print axioms rootU
#print axioms rootJ
#print axioms fromRoots
end
end Boundary214
