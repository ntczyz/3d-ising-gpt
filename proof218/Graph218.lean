import Free218
import Move218
import Content218
set_option autoImplicit false
namespace Cumulant218

structure Wire (V R : Type) where
  x : V
  y : V
  t : R

variable {V R : Type} [DecidableEq V] [CommRing R]

noncomputable def table (G : List (Wire V R)) : (V→ℕ)→R :=
  match G with
  | [] => initial V R
  | e::l => fun s => table l s + e.t*table l (port e.x+port e.y+s)

def regular (G : List (Wire V R)) : Prop :=
  match G with
  | [] => True
  | _::l => regular l ∧ ∃a,a*table l 0=1

theorem insert_normalized (e : Wire V R) (G : List (Wire V R)) (a b : R)
    (p : a*table G 0=1) :
    (fun s => b*table (e::G) s) =
    tilt e.x e.y e.t (b*table G 0) (fun s => a*table G s) := by
  funext s
  rw [table,tilt]
  linear_combination -b*(table G s+e.t*table G (port e.x+port e.y+s))*p

theorem measuredGraph (G : List (Wire V R)) (d : R)
    (h : regular G) (u : d*table G 0=1) :
    measured (Grade.plain R) (fun s => d*table G s) := by
  induction G generalizing d with
  | nil =>
    have a : initial V R 0=1 := initialInd.1
    rw [table,a,mul_one] at u
    simp only [u,one_mul,table]
    exact initialMeasured
  | cons e G ih =>
    obtain ⟨j,a,p⟩ := h
    rw [insert_normalized e G a d p]
    apply marked _ _ _ _ _ _ (ih a j p) trivial
    simp only [table,add_zero] at u
    linear_combination u + d*e.t*table G (port e.x+port e.y)*p

theorem exactDiv (G : List (Wire V R)) (d : R) (h : regular G)
    (u : d*table G 0=1) (m : ℕ) (c : V) (L : List V) (p : L.length+1=2*m) :
    (2:R)^(m-1) ∣ cumulant c (fun s => d*table G s) L :=
  baseParity _ _ _ _ (measuredGraph G d h u) p

theorem cutoff (G : List (Wire V R)) (d : R) (h : regular G) (u : d*table G 0=1)
    (r : ℕ) (c : V) (L : List V) (p : 2*r<L.length+1) (j : (2:R)^r=0) :
    cumulant c (fun s => d*table G s) L=0 := by
  obtain ⟨w,_,e⟩ := content L c _ _ (measuredGraph G d h u)
  rw [e,show L.length/2=r+(L.length/2-r) by omega,pow_add,j,zero_mul,zero_mul]

#print axioms insert_normalized
#print axioms measuredGraph
#print axioms exactDiv
#print axioms cutoff
end Cumulant218
