import Graph218
set_option autoImplicit false
namespace Cumulant218
variable {V R : Type} [DecidableEq V] [CommRing R]

def source (L : List V) : V→ℕ :=
  match L with
  | [] => 0
  | x::xs => port x+source xs

def known (n : ℕ) (f g : (V→ℕ)→R) : Prop :=
  ∀L : List V,L.length<n → f (source L)=g (source L)

theorem cumulant_gap (c : V) (L : List V) (f g : (V→ℕ)→R)
    (h : known (L.length+1) f g) :
    cumulant c f L-cumulant c g L=f (source (c::L))-g (source (c::L)) := by
  induction L generalizing R with
  | nil => simp [cumulant,source]
  | cons x xs ih =>
    have u : f (port x)=g (port x) := by
      simpa [source] using h [x] (by simp)
    have p : known (xs.length+1) (probe x f) (probe x g) := by
      intro L e
      have a := h L (by simp; omega)
      have b := h (x::L) (by simp;omega)
      rw [source] at b
      simp only [probe,u,a,b]
    have w := congrArg Jet.top (ih _ _ p)
    have j := h (c::xs) (by simp)
    rw [cumulant,cumulant]
    rw [top_sub,top_sub] at w
    simp only [probe,u,j] at w
    rw [source,source,add_left_comm]
    simp only [source] at w
    rw [w]
    ring

theorem recover (G : List (Wire V R)) (d : R) (r : ℕ) (c : V) (L : List V)
    (g : (V→ℕ)→R) (h : regular G) (u : d*table G 0=1) (p : 2*r<L.length+1)
    (j : (2:R)^r=0) (k : known (L.length+1) (fun s=>d*table G s) g) :
    d*table G (source (c::L)) = g (source (c::L)) - cumulant c g L := by
  have a := cumulant_gap c L _ _ k
  rw [cutoff _ _ h u r _ _ p j] at a
  linear_combination -a

theorem repeated (x : V) (G : List (Wire V R)) (s : V→ℕ) :
    table G (port x+port x+s)=table G s := by
  induction G generalizing s with
  | nil => exact (initialInd.2 x s).1
  | cons e G ih =>
    simp only [table,ih,add_left_comm (port e.x+port e.y) (port x+port x)]

#print axioms cumulant_gap
#print axioms recover
#print axioms repeated
end Cumulant218
