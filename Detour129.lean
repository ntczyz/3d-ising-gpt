import Mathlib.Logic.Relation
import Mathlib.Data.Real.Basic
namespace Detour129
-- b=true is the summed side, b=false the pinned side. d counts from the seam.
structure V where
  b : Bool
  d : Nat
  y : Nat
  h : Nat
deriving DecidableEq
def valid (m l n : Nat) (p : V) := p.d<m ∧ p.y<l ∧ p.h<n
def adj (p q : V) :=
  (p.b=q.b ∧ p.d=q.d ∧ p.y=q.y ∧ (p.h+1=q.h ∨ q.h+1=p.h)) ∨
  (p.b=q.b ∧ p.d=q.d ∧ p.h=q.h ∧ (p.y+1=q.y ∨ q.y+1=p.y)) ∨
  (p.b=q.b ∧ p.y=q.y ∧ p.h=q.h ∧ (p.d+1=q.d ∨ q.d+1=p.d)) ∨
  (p.b≠q.b ∧ p.d=0 ∧ q.d=0 ∧ p.y=q.y ∧ p.h=q.h)

-- dmax=m−1; the unused next layer is colored uniformly.
def col (dmax y0 : Nat) (p : V) : Bool :=
  let ordinary := ((max p.d p.h+p.y)%2 == 1)
  if p.h>dmax then ((dmax+y0)%2 == 1)
  else if p = ⟨false,dmax,y0,0⟩ then !ordinary else ordinary

def Reach (m l n : Nat) (q : V → Bool) (p r : V) :=
  Relation.ReflTransGen (fun a b => valid m l n a ∧ valid m l n b ∧ adj a b ∧ q a=q b) p r

theorem adj_sym {p q : V} (h : adj p q) : adj q p := by
  rcases h with ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ | ⟨a,b,c,d,e⟩
  · exact Or.inl ⟨a.symm,b.symm,c.symm,d.symm⟩
  · exact Or.inr (Or.inl ⟨a.symm,b.symm,c.symm,d.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a.symm,b.symm,c.symm,d.symm⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨Ne.symm a,c,b,d.symm,e.symm⟩))
theorem rev {m l n q p r} (h : Reach m l n q p r) : Reach m l n q r p := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    exact (Relation.ReflTransGen.single ⟨step.2.1,step.1,adj_sym step.2.2.1,step.2.2.2.symm⟩).trans ih

theorem segment {m l n q} (p : Nat → V) (lo hi : Nat) (le : lo≤hi)
    (ok : ∀ k, lo≤k → k≤hi → valid m l n (p k))
    (step : ∀ k, lo≤k → k<hi → adj (p k) (p (k+1)) ∧ q (p k)=q (p (k+1))) :
    Reach m l n q (p lo) (p hi) := by
  induction hi,le using Nat.le_induction with
  | base => exact .refl
  | succ a ha ih =>
    have reach := ih (fun k hk h => ok k hk (by (try dsimp only); omega)) (fun k hk h => step k hk (by (try dsimp only); omega))
    exact Relation.ReflTransGen.tail reach ⟨ok a ha (by (try dsimp only); omega),ok _ (by (try dsimp only); omega) (by (try dsimp only); omega),step a ha (by (try dsimp only); omega)⟩

theorem route (dmax l n y0 d y : Nat) (hd : d≤dmax) (hy : y<l) (hn : dmax<n)
    (good : (d,y)≠(dmax,y0)) :
    Reach (dmax+1) l n (col dmax y0) ⟨true,d,y,0⟩ ⟨false,d,y,0⟩ := by
  have clean (b : Bool) (k : Nat) (hk : k≤d) :
      col dmax y0 ⟨b,d,y,k⟩ = ((d+y)%2==1) := by
    have e : (V.mk b d y k) ≠ ⟨false,dmax,y0,0⟩ := by intro eq; cases eq; exact good rfl
    simp [col,show ¬k>dmax by (try dsimp only); omega,e,max_eq_left hk]
  have up (b : Bool) : Reach (dmax+1) l n (col dmax y0) ⟨b,d,y,0⟩ ⟨b,d,y,d⟩ := by
    apply segment (fun k => ⟨b,d,y,k⟩) 0 d (by (try dsimp only); omega)
    · intro k _ hk; exact ⟨by (try dsimp only); omega,hy,by (try dsimp only); omega⟩
    · intro k _ hk
      exact ⟨Or.inl ⟨rfl,rfl,rfl,Or.inl rfl⟩,(clean b k (by (try dsimp only); omega)).trans (clean b _ (by (try dsimp only); omega)).symm⟩
  have floorCol (b : Bool) (k : Nat) (hk : k≤d) :
      col dmax y0 ⟨b,k,y,d⟩ = ((d+y)%2==1) := by
    have e : (V.mk b k y d) ≠ ⟨false,dmax,y0,0⟩ := by
      intro eq; cases eq; have : dmax=0 := by (try dsimp only); omega
      subst dmax; exact good rfl
    simp [col,show ¬d>dmax by (try dsimp only); omega,e,max_eq_right hk]
  have floorPath (b : Bool) : Reach (dmax+1) l n (col dmax y0) ⟨b,0,y,d⟩ ⟨b,d,y,d⟩ := by
    apply segment (fun k => ⟨b,k,y,d⟩) 0 d (by (try dsimp only); omega)
    · intro k _ hk; exact ⟨by (try dsimp only); omega,hy,by (try dsimp only); omega⟩
    · intro k _ hk
      exact ⟨Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,Or.inl rfl⟩)),
        (floorCol b k (by (try dsimp only); omega)).trans (floorCol b _ (by (try dsimp only); omega)).symm⟩
  have seam : Reach (dmax+1) l n (col dmax y0) ⟨true,0,y,d⟩ ⟨false,0,y,d⟩ :=
    .single ⟨⟨by (try dsimp only); omega,hy,by (try dsimp only); omega⟩,⟨by (try dsimp only); omega,hy,by (try dsimp only); omega⟩,
      Or.inr (Or.inr (Or.inr ⟨(by change true ≠ false; decide),rfl,rfl,rfl,rfl⟩)),
      (floorCol true 0 (by (try dsimp only); omega)).trans (floorCol false 0 (by (try dsimp only); omega)).symm⟩
  exact (up true).trans ((rev (floorPath true)).trans (seam.trans ((floorPath false).trans (rev (up false)))))

theorem bypass (dmax l n y0 : Nat) (hy : y0+2<l) (hn : dmax+1<n) :
    Reach (dmax+1) l n (col dmax y0) ⟨true,dmax,y0,0⟩ ⟨false,dmax,y0+2,0⟩ := by
  have climb (y : Nat) (ey : y=y0 ∨ y=y0+2) :
      Reach (dmax+1) l n (col dmax y0) ⟨true,dmax,y,0⟩ ⟨true,dmax,y,dmax+1⟩ := by
    have c (k : Nat) (_hk : k≤dmax+1) :
        col dmax y0 ⟨true,dmax,y,k⟩ = ((dmax+y0)%2==1) := by
      by_cases h : k>dmax
      · simp [col,h]
      · rcases ey with rfl|rfl <;> simp [col,h,max_eq_left (by (try dsimp only); omega : k≤dmax),Nat.add_assoc,Nat.add_mod]
    apply segment (fun k => ⟨true,dmax,y,k⟩) 0 _ (by (try dsimp only); omega)
    · intro k _ hk; exact ⟨by (try dsimp only); omega,by dsimp only; rcases ey with rfl|rfl <;> omega,by (try dsimp only); omega⟩
    · intro k _ hk
      exact ⟨Or.inl ⟨rfl,rfl,rfl,Or.inl rfl⟩,(c k (by (try dsimp only); omega)).trans (c _ (by (try dsimp only); omega)).symm⟩
  have bridge : Reach (dmax+1) l n (col dmax y0)
      ⟨true,dmax,y0,dmax+1⟩ ⟨true,dmax,y0+2,dmax+1⟩ := by
    apply segment (fun k => ⟨true,dmax,k,dmax+1⟩) y0 (y0+2) (by (try dsimp only); omega)
    · intro k _ hk; exact ⟨by (try dsimp only); omega,by (try dsimp only); omega,hn⟩
    · intro k _ _; exact ⟨Or.inr (Or.inl ⟨rfl,rfl,rfl,Or.inl rfl⟩),by simp [col]⟩
  exact (climb _ (Or.inl rfl)).trans (bridge.trans ((rev (climb _ (Or.inr rfl))).trans
    (route dmax l n y0 dmax (y0+2) (by (try dsimp only); omega) hy (by (try dsimp only); omega) (by simp))))
end Detour129





