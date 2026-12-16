import Mathlib.Algebra.BigOperators.Ring
namespace Plane212
open Finset

variable {ι R : Type} [DecidableEq ι] [CommRing R]

theorem keep (h2 : (2:R)=0) (s : Finset ι) (t : ι → ι) (f : ι → R)
    (hm : ∀ x ∈ s, t x ∈ s)
    (ht : ∀ x ∈ s, t (t x)=x) (hf : ∀ x, f (t x) = f x) :
    (∑ i ∈ s, f i) = ∑ i ∈ s.filter (fun i => t i=i), f i := by
  rw [← sum_filter_add_sum_filter_not s (fun i => t i=i) f]
  suffices hz : (∑ i ∈ s.filter (fun i => ¬ t i=i), f i) = 0 by rw [hz,add_zero]
  apply sum_involution (fun i _ => t i)
  · intro i _
    rw [hf,← two_mul,h2,zero_mul]
  · exact fun _ hi _ => (mem_filter.mp hi).2
  · intro i hi
    obtain ⟨h,g⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hm i h,fun e => g (e.symm.trans (ht i h))⟩
  · exact fun _ hi => ht _ (mem_filter.mp hi).1

theorem keep_quarter (h2 : (2:R)=0) (s : Finset ι) (r : ι → ι)
    (f : ι → R) (hm : ∀ x ∈ s, r x ∈ s)
    (h4 : ∀ x, r (r (r (r x)))=x) (hf : ∀ x, f (r x) = f x) :
    (∑ i ∈ s, f i) = ∑ i ∈ s.filter (fun i => r i=i), f i := by
  let t := fun i => r (r i)
  have a := keep h2 s t f (fun i hi => hm _ (hm i hi)) (fun i _ => h4 i)
    (fun i => (hf (r i)).trans (hf i))
  have b : ∀ i ∈ s.filter (fun i => t i=i), r i ∈ s.filter (fun i => t i=i) := by
    intro i hi
    obtain ⟨hi,e⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hm _ hi,congrArg r e⟩
  rw [a,keep h2 _ r f b (fun _ hi => (mem_filter.mp hi).2) hf]
  apply sum_congr _ (fun _ _ => rfl)
  ext i
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(congrArg r h.2).trans h.2⟩,h.2⟩⟩

/-- When all the simultaneous fixed points of r and t lie in p,
    p can replace the full set in characteristic two. -/
theorem reduce (h2 : (2:R)=0) (s p : Finset ι) (r t : ι → ι)
    (f : ι → R) (sub : p⊆s)
    (rm : ∀ x ∈ s, r x ∈ s) (rp : ∀ x ∈ p, r x ∈ p)
    (tm : ∀ x ∈ s, t x ∈ s) (tp : ∀ x ∈ p, t x=x)
    (h4 : ∀ x, r (r (r (r x)))=x) (ht : ∀ x, t (t x)=x)
    (comm : ∀ x, r (t x)=t (r x))
    (fr : ∀ x, f (r x)=f x) (ft : ∀ x, f (t x)=f x)
    (geom : ∀ x ∈ s, r x=x → t x=x → x ∈ p) :
    (∑ i ∈ s, f i) = ∑ i ∈ p, f i := by
  have h : ∀ i ∈ s.filter (fun i => r i=i), t i ∈ s.filter (fun i => r i=i) := by
    intro i hi
    obtain ⟨hi,e⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨tm i hi,(comm i).trans (congrArg t e)⟩
  rw [keep_quarter h2 s r f rm h4 fr,keep h2 _ t f h (fun x _ => ht x) ft,
    keep_quarter h2 p r f rp h4 fr]
  apply sum_congr _ (fun _ _ => rfl)
  ext i
  simp only [mem_filter]
  exact ⟨fun g => ⟨geom i g.1.1 g.1.2 g.2,g.1.2⟩,
    fun g => ⟨⟨sub g.1,g.2⟩,tp i g.1⟩⟩

theorem fixed_matching {V : Type} (r : V → V) (e : V → V → Prop)
    (hr : ∀ x y, e x y → e (r x) (r y))
    (hu : ∀ x y z, e x y → e x z → y=z) :
    ∀ x y, r x=x → e x y → r y=y := by
  intro x y hx h
  have v := hr x y h
  rw [hx] at v
  exact hu x _ _ v h

#print axioms keep
#print axioms keep_quarter
#print axioms reduce
#print axioms fixed_matching
end Plane212
