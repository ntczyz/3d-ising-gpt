import Threshold228
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

open Real Filter
open scoped Topology

def lowerEnvelope (K:ℕ→ℝ) (N:ℕ) :=
  sInf ((fun n=>1/(K n*thresholdFactor n)) '' Set.Icc 1 N)

theorem envelopeBounds (Kc:ℝ) (K:ℕ→ℝ) (N:ℕ) (hc:0<Kc) (hn:0<N) (a:sharp Kc)
    (e:∀n,0<n→isThreshold n (K n)) :
    1/Kc≤lowerEnvelope K N ∧ lowerEnvelope K N≤1/(K N*thresholdFactor N) := by
  have p : 1/Kc∈lowerBounds ((fun n=>1/(K n*thresholdFactor n)) '' Set.Icc 1 N) := by
    rintro _ ⟨i,h,rfl⟩
    exact upperTemp _ _ i hc h.1 a (e i h.1)
  have t : 1/(K N*thresholdFactor N)∈((fun n=>1/(K n*thresholdFactor n)) '' Set.Icc 1 N) :=
    ⟨N,⟨hn,le_rfl⟩,rfl⟩
  exact ⟨le_csInf ⟨_,t⟩ p,csInf_le ⟨_,p⟩ t⟩

theorem envelopeMono (Kc:ℝ) (K:ℕ→ℝ) (hc:0<Kc) (a:sharp Kc)
    (e:∀n,0<n→isThreshold n (K n)) :
    AntitoneOn (lowerEnvelope K) (Set.Ici 1) := by
  intro N hN M _ h
  unfold lowerEnvelope
  refine le_csInf ⟨_,N,⟨hN,le_rfl⟩,rfl⟩ ?_
  rintro _ ⟨i,hi,rfl⟩
  refine csInf_le ?_ ⟨i,⟨hi.1,hi.2.trans h⟩,rfl⟩
  refine ⟨1/Kc,?_⟩
  rintro _ ⟨j,hj,rfl⟩
  exact upperTemp _ _ j hc hj.1 a (e j hj.1)

theorem upperEnvelopes (Kc:ℝ) (K:ℕ→ℝ) (hc:0<Kc) (a:sharp Kc) (b:regularBelow Kc)
    (e:∀n,0<n→isThreshold n (K n)) :
    Tendsto (lowerEnvelope K) atTop (𝓝 (1/Kc)) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro d hd
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact hd.trans_le (envelopeBounds Kc K n hc hn a e).1
  · intro d hd
    filter_upwards [(upperLimit _ _ hc a b e).eventually (gt_mem_nhds hd),
      eventually_gt_atTop (0:ℕ)] with n g hn
    exact (envelopeBounds Kc K n hc hn a e).2.trans_lt g

/-- Conditional formalization of (8.3). The two outside theorems are displayed
    as hypotheses on the physical pressure derivative, not on the roots. -/
theorem criticalRecovery (Kc:ℝ) (hc:0<Kc) (a:sharp Kc) (b:regularBelow Kc) :
    ∃K:ℕ→ℝ,(∀n,0<n→IsLeast {x:ℝ | isThreshold n x} (K n)) ∧
      Tendsto K atTop (𝓝 Kc) ∧
      (∀n,0<n→1/Kc≤lowerEnvelope K n) ∧
      AntitoneOn (lowerEnvelope K) (Set.Ici 1) ∧
      Tendsto (lowerEnvelope K) atTop (𝓝 (1/Kc)) := by
  have t (n:ℕ) : ∃k:ℝ,0<n→IsLeast {x:ℝ | isThreshold n x} k := by
    by_cases h:0<n
    · obtain ⟨k,p⟩ := existsLeastThreshold Kc n hc h a
      exact ⟨k,fun _=>p⟩
    exact ⟨0,fun q=>(h q).elim⟩
  choose K h using t
  have e (n:ℕ) (hn:0<n) : isThreshold n (K n) := (h n hn).1
  exact ⟨K,h,thresholdLimit _ _ hc a b e,fun n hn=>(envelopeBounds Kc K n hc hn a e).1,
    envelopeMono Kc K hc a e,upperEnvelopes _ _ hc a b e⟩

#check criticalRecovery
#print axioms envelopeBounds
#print axioms envelopeMono
#print axioms upperEnvelopes
#print axioms criticalRecovery

end Audit228
end
