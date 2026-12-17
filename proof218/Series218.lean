import Unit218
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.ZMod.Basic
set_option autoImplicit false
namespace Cumulant218
variable {V R : Type} [DecidableEq V] [CommRing R]

theorem inverse_series (f : PowerSeries R) (p : PowerSeries.constantCoeff R f=1) :
    ∃d,d*f=1 := by
  exact ⟨PowerSeries.invOfUnit f 1,by rw [mul_comm];exact PowerSeries.mul_invOfUnit _ _ p⟩

theorem coeffDiv (m n : ℕ) (f : PowerSeries ℤ) (h : (2:PowerSeries ℤ)^m ∣ f) :
    (2:ℤ)^m ∣ PowerSeries.coeff ℤ n f := by
  obtain ⟨y,p⟩ := h
  refine ⟨PowerSeries.coeff ℤ n y,?_⟩
  have t : (PowerSeries.C ℤ) ((2:ℤ)^m)=(2:PowerSeries ℤ)^m := by simp
  rw [p,←t,PowerSeries.coeff_C_mul]

theorem equalTemp (G : List (Wire V (PowerSeries ℤ))) (h : ∀e∈G,e.t=PowerSeries.X) :
    ∃d,d*table G 0=1 ∧ ∀m n:ℕ,∀c:V,∀L:List V,L.length+1=2*m →
    (2:ℤ)^(m-1) ∣ PowerSeries.coeff ℤ n (cumulant c (fun s=>d*table G s) L) := by
  have j : ∀e∈G,PowerSeries.constantCoeff ℤ e.t=0 := by
    intro e he
    rw [h _ he,PowerSeries.constantCoeff_X]
  obtain ⟨d,t,v⟩ := universal G _ j inverse_series
  exact ⟨d,t,fun m n c L p => coeffDiv _ _ _ (v _ _ _ p)⟩

theorem twoPower (r : ℕ) : (2:PowerSeries (ZMod (2^r)))^r=0 := by
  have j := congrArg (PowerSeries.C (ZMod (2^r))) (ZMod.natCast_self (2^r))
  simpa only [Nat.cast_pow,Nat.cast_ofNat,map_pow,map_ofNat,map_zero] using j

theorem sufficient (r : ℕ) (G : List (Wire V (PowerSeries (ZMod (2^r)))))
    (h : ∀e∈G,PowerSeries.constantCoeff _ e.t=0) :
    ∃d, d*table G 0=1 ∧ ∀ c:V,∀L:List V,2*r<L.length+1 →
      cumulant c (fun s=>d*table G s) L=0 := by
  obtain ⟨p,d,u⟩ := regularBase G _ h inverse_series
  exact ⟨d,u,fun c L j => cutoff _ _ p u _ _ _ j (twoPower r)⟩

theorem power_series_closure [Fintype V] (r : ℕ) (G : List (Wire V (PowerSeries (ZMod (2^r)))))
    (h : ∀e∈G,PowerSeries.constantCoeff _ e.t=0)
    (e : Wire V (PowerSeries (ZMod (2^r)))) (v : PowerSeries.constantCoeff _ e.t=0) :
    ∃a d,d*table G 0=1∧a*table (e::G) 0=1 ∧
    ∀g, known (2*r+1) (fun s=>d*table G s) g →
    ∀L:List V,L.length≤2*r → a*table (e::G) (source L)=update r g e (a*table G 0) L := by
  have p : ∀f∈e::G,PowerSeries.constantCoeff _ f.t=0 := by
    intro f hf
    rcases List.mem_cons.mp hf with rfl|t
    · exact v
    · exact h f t
  obtain ⟨w,d,u⟩ := regularBase G _ h inverse_series
  obtain ⟨_,a,y⟩ := regularBase _ _ p inverse_series
  exact ⟨a,d,u,y,fun g k => closure G d e a r w u (twoPower r) g k⟩

#print axioms inverse_series
#print axioms coeffDiv
#print axioms equalTemp
#print axioms twoPower
#print axioms sufficient
#print axioms power_series_closure
end Cumulant218
