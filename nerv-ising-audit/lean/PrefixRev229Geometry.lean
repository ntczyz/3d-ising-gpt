import PrefixRev229Axes
import PrefixRev229Receive
import IsingPort.Match
import Beta.Spatial
open IsingPort Cubic Cubic.Spatial Filter Real Topology
noncomputable section
namespace Rev229

structure FieldGeometry (S : Cubic.Spatial.Moments) (m : ℕ → ℝ) (C : ℝ) : Prop where
  limits : FreeLimits S
  rate : ∃ p : ℝ, 0 < p ∧ Tendsto (fun r => axial S (2*r) / axial S r) atTop (𝓝 p)
  anti : Antitone (axial S)
  pair : ∀ u, axial S (walkLength u) ≤ S 2 (sites2 u)
  C_one : 1 ≤ C
  m_pos : ∀ j, 0 < m j
  m_square : ∀ j, (m j)^2 = axial S j
  middle : ∀ r, Plus.central onset 0 r ≤ C * m (r+1)
  scale : ∀ a j : ℕ, 1 ≤ a → a ≤ j → (a:ℝ) * m a ≤ C * j * m j

theorem unpackAxes {F : Line} {S : F.Moments} (hf : F.Laws)
    (h : F.Free S) (v : F.Separated S) (c : AxisControl F S) (e : Reading F) :
    ∃ (m : ℕ → ℝ) (C : ℝ), FieldGeometry (e.moments S) m C := by
  obtain ⟨aa,bb,m,C,cp,mp,mid,sp⟩ := c
  rw [e.le,e.one] at cp
  have pm (j : ℕ) : 0 < e.map (m j) := by
    have w := (e.lt _ _).mp (mp j).1
    rwa [e.zero] at w
  refine ⟨fun j => e.map (m j),e.map C,(e.free hf S).mp h,
    ((e.separated S).mp v).1,?_,?_,cp,pm,?_,?_,?_⟩
  · intro i j hij
    have a := aa i j hij
    rwa [e.le,e.axial,e.axial] at a
  · intro u
    have p := bb u
    rw [e.le,e.axial] at p
    exact p
  · intro j
    have w := congrArg e.map (mp j).2
    rwa [e.mul,e.axial,←sq] at w
  · intro r
    have w := mid r
    rwa [e.le,centerToPlus hf e,e.mul] at w
  · intro a j h1 h2
    have ha : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a from h1)
    have q : F.le F.o (F.div (F.natural j) (F.natural a)) := by
      rw [e.le,e.one,e.div,e.natural,e.natural,one_le_div ha]
      exact_mod_cast h2
    obtain ⟨b,hb,hm⟩ := sp a j h1 h2 q
    rw [e.le,e.div,e.natural,e.natural,le_div_iff₀ ha] at hb
    rw [e.le,e.mul,e.mul] at hm
    have w := mul_le_mul_of_nonneg_left hb (mul_pos (zero_lt_one.trans_le cp) (pm j)).le
    linarith only [w,mul_le_mul_of_nonneg_left hm ha.le]

theorem readGrid (h : GridSupply) :
    ∃ S m C, FieldGeometry S m C := by
  obtain ⟨F,hf,S,fr,s,axc⟩ := h
  obtain ⟨e⟩ := readable F hf
  obtain ⟨m,C,g⟩ := unpackAxes hf fr s axc e
  exact ⟨_,m,C,g⟩

#print axioms unpackAxes
#print axioms readGrid

end Rev229
