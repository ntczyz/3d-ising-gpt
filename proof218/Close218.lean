import Restore218
set_option autoImplicit false
namespace Cumulant218
open Finset
variable {V R : Type} [DecidableEq V] [CommRing R] [Fintype V]

def total (s : V→ℕ) := ∑x,s x
def truncate (n : ℕ) (f : (V→ℕ)→R) (s : V→ℕ) : R := if total s≤n then f s else 0

theorem nextTotal (x : V) (s : V→ℕ) : total (port x+s)=1+total s := by
  simp [total,port,sum_add_distrib]

theorem totalSource (L : List V) : total (source L)=L.length := by
  induction L with
  | nil => simp [source,total]
  | cons x xs ih => rw [source,nextTotal,ih,List.length_cons,add_comm]

theorem oddTable (G : List (Wire V R)) (s : V→ℕ) (p : total s%2=1) :
    table G s=0 := by
  induction G generalizing s with
  | nil =>
    classical
    have q : ¬(∀ x,s x%2=0) := by
      intro i
      have a : (2:ℕ) ∣ total s :=
        dvd_sum (fun x _ => Nat.dvd_of_mod_eq_zero (i x))
      omega
    exact if_neg q
  | cons e G ih =>
    have k : total (port e.x+port e.y+s)%2=1 := by
      rw [add_assoc,nextTotal,nextTotal]
      omega
    simp only [table,ih s p,ih _ k,mul_zero,add_zero]

theorem masked (G : List (Wire V R)) (d : R) (r : ℕ) (g : (V→ℕ)→R)
    (k : known (2*r+1) (fun s=>d*table G s) g) :
    known (2*r+2) (fun s=>d*table G s) (truncate (2*r) g) := by
  intro L l
  rw [truncate,totalSource]
  split
  · exact k L (by omega)
  · change d*table G (source L)=0
    rw [oddTable G (source L) (by rw [totalSource];omega),mul_zero]

def restore (r : ℕ) (g : (V→ℕ)→R) (L : List V) : R :=
  if L.length≤2*r+1 then truncate (2*r) g (source L)
  else match L with
  | [] => 0
  | c::xs => -cumulant c (truncate (2*r) g) xs

theorem first_level (G : List (Wire V R)) (d : R) (r : ℕ)
    (h : regular G) (u : d*table G 0=1) (j : (2:R)^r=0)
    (g : (V→ℕ)→R) (k : known (2*r+1) (fun s=>d*table G s) g)
    (L : List V) (l : L.length≤2*r+2) :
    d*table G (source L)=restore r g L := by
  have w := masked G d r g k
  rw [restore]
  split
  · exact w L (by omega)
  · cases L with
    | nil => simp at *
    | cons c xs =>
      simp only [List.length_cons] at *
      have y : known (xs.length+1) (fun s=>d*table G s) (truncate (2*r) g) :=
        fun m a => w m (by omega)
      rw [recover _ _ r _ _ _ h u (by omega) j y]
      have b : truncate (2*r) g (source (c::xs))=0 :=
        if_neg (by rw [totalSource,List.length_cons];omega)
      rw [b,zero_sub]

def update (r : ℕ) (g : (V→ℕ)→R) (e : Wire V R) (a : R) (L : List V) : R :=
  a*(g (source L)+e.t*restore r g (e.x::e.y::L))

theorem closure (G : List (Wire V R)) (d : R) (e : Wire V R) (a : R)
    (r : ℕ) (h : regular G) (u : d*table G 0=1) (j : (2:R)^r=0)
    (g : (V→ℕ)→R) (k : known (2*r+1) (fun s=>d*table G s) g)
    (L : List V) (l : L.length≤2*r) :
    a*table (e::G) (source L)=update r g e (a*table G 0) L := by
  have i := congrFun (insert_normalized e G d a u) (source L)
  have b := first_level _ _ _ h u j g k (e.x::e.y::L) (by simp;omega)
  simp only [source,←add_assoc] at b
  rw [update,←b,←k L (by omega)]
  exact i

theorem unitRead (G : List (Wire V R)) (d : R) (e : Wire V R) (a : R) (r : ℕ)
    (u : d*table G 0=1) (v : a*table (e::G) 0=1)
    (g : (V→ℕ)→R) (k : known (2*r+1) (fun s=>d*table G s) g) (rr : 1≤r) :
    (a*table G 0)*(1+e.t*g (port e.x+port e.y))=1 := by
  have p := k [e.x,e.y] (by simp;omega)
  simp only [source,add_zero] at p
  rw [←p]
  simp only [table,add_zero] at v
  linear_combination v + a*e.t*table G (port e.x+port e.y)*u

#print axioms nextTotal
#print axioms totalSource
#print axioms oddTable
#print axioms masked
#print axioms first_level
#print axioms closure
#print axioms unitRead
end Cumulant218
