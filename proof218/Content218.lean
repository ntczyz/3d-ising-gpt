import Probe218
set_option autoImplicit false
namespace Cumulant218
variable {V R : Type} [DecidableEq V] [CommRing R]

def cumulant {S : Type} [CommRing S] (c : V) (f : (V→ℕ)→S) (L : List V) : S :=
  match L with
  | [] => f (port c)
  | x::xs => (cumulant c (probe x f) xs).top

theorem jetScale (i : ℕ) (x : Jet R) : ((2:Jet R)^i*x).top=(2:R)^i*x.top := by
  induction i with
  | zero => simp
  | succ n ih => rw [pow_succ',pow_succ',mul_assoc,mul_assoc,two_mul,two_mul,top_add,ih]

theorem content (C : List V) (c : V) (F : Grade R) (f : (V→ℕ)→R)
    (h : measured F f) :
    ∃ w:R, (if C.length%2=0 then F.O w else F.E w) ∧
      cumulant c f C=(2:R)^(C.length/2)*w := by
  induction C generalizing R with
  | nil => exact ⟨_,h 0 c,by simp [cumulant]⟩
  | cons x xs ih =>
    obtain ⟨w,u,v⟩ := ih _ _ (extra x _ _ h)
    rw [List.length_cons]
    by_cases s : xs.length%2=0
    · rw [if_pos s] at u
      refine ⟨w.top,?_,?_⟩
      · rw [if_neg (show ¬(xs.length+1)%2=0 by omega)]
        exact u.2
      rw [cumulant,v,jetScale,show (xs.length+1)/2=xs.length/2 by omega]
    · rw [if_neg s] at u
      obtain ⟨z,q,g⟩ := u.2
      refine ⟨z,?_,?_⟩
      · rw [if_pos (show (xs.length+1)%2=0 by omega)]
        exact q
      rw [cumulant,v,jetScale,g,show (xs.length+1)/2=xs.length/2+1 by omega,
        pow_succ,mul_assoc]

theorem baseParity (m : ℕ) (c : V) (L : List V) (f : (V→ℕ)→R)
    (h : measured (Grade.plain R) f) (p : L.length+1=2*m) :
    (2:R)^(m-1) ∣ cumulant c f L := by
  obtain ⟨w,_,g⟩ := content L c _ _ h
  rw [show m-1=L.length/2 by omega]
  exact ⟨w,g⟩

theorem oddZero (c : V) (L : List V) (f : (V→ℕ)→R)
    (h : measured (Grade.plain R) f) (p : L.length%2=0) :
    cumulant c f L = 0 := by
  obtain ⟨w,j,g⟩ := content L c _ _ h
  rw [if_pos p] at j
  change w=0 at j
  rw [g,j,mul_zero]

#print axioms jetScale
#print axioms content
#print axioms baseParity
#print axioms oddZero
end Cumulant218
