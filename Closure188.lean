import Band188

/-! Coefficients from the root neighbourhood.  Local identities use only
adjacency and two-edge multiplicities. No order-ten moments as input. -/
namespace Closure188
noncomputable section

def pair (p : ℝ) := p*(p-1)/2
def triple (p : ℝ) := p*(p-1)*(p-2)/6

/-- p,q are the numbers of available spokes on either root.
s is the number of rails. u,x (resp. v,y) sum the shortest-walk
multiplicities (resp. their squares) on the two outer sides. -/
structure Patch where
  p : ℝ
  q : ℝ
  s : ℝ
  u : ℝ
  v : ℝ
  x : ℝ
  y : ℝ

namespace Patch
variable (g : Patch)

def leftCorner := (g.v-g.u)/2
def rightCorner := (g.y-g.x)/2
def pairs := pair g.p + pair g.q
def triples := triple g.p + triple g.q
def splitArms := g.q*pair g.p + g.p*pair g.q
def mass := 4*g.pairs
def dd := 16*g.triples + 4*g.splitArms
def gd := -24*g.triples - 4*g.splitArms
def LL := 4*(g.pairs + g.p*(g.p-1)^2 + g.q*(g.q-1)^2)
def AA := 8*((g.p-2)*(pair g.p+g.leftCorner) +
             (g.q-2)*(pair g.q+g.rightCorner)+pair g.s)
def GG := 36*g.triples+4*g.splitArms +
    4*(g.s*(g.p+g.q-2)+4*pair g.s+(g.p-2)*g.v+g.u+(g.q-2)*g.y+g.x)

/-- Two spokes in a single root star. The seven terms count the common
normalization, odd flips, one unused spoke, the cubic vector, a length-two
path, and a second path when a corner is present (summed over leaf pairs). -/
def side (p q k : ℝ) :=
  pair p * (2*(1+p+q)-2+2*(p-2)+2+1) + k

def direct := 2*(side g.p g.q g.leftCorner + side g.q g.p g.rightCorner)
def low := -(2*g.mass+g.LL)
def twoEdges := 2*(g.pairs+g.leftCorner+g.rightCorner)

def ve := 4*((2*g.p+g.q+1)*pair g.p + (2*g.q+g.p+1)*pair g.q)
theorem source_cancel : g.direct - g.low - g.twoEdges - g.LL = g.ve := by
  unfold direct low twoEdges ve side mass pairs
  ring

def X := g.dd+2*g.ve
def Y := 2*g.gd+g.AA-g.LL
def Z := g.GG
def Q (n : ℝ) := g.X + (n+3)*g.Y + pair (n+3)*g.Z

theorem zero_all : g.Q 0 =
    (16*g.p-28)*pair g.p + (16*g.q-28)*pair g.q -20*g.triples
    +72*pair g.s+12*g.s*(g.p+g.q-2)
    +12*((g.p-1)*g.u+(g.q-1)*g.x+4*((g.p-2)*g.leftCorner+(g.q-2)*g.rightCorner)) := by
  unfold Q X Y Z dd gd ve AA LL GG pairs splitArms leftCorner rightCorner pair
  ring

/-- Fourth walk moment and the two placements of the B2 correction. -/
def M := (g.p+g.q)^2 + 4*g.p*g.q + g.p+g.q+6*g.s+g.v+g.y
def tail := -(g.p+g.q) + 2*g.p*g.q + 4*g.s+g.v+g.y
def middle := (g.p+g.q)*(g.p+g.q-1) + 2*(g.leftCorner+g.rightCorner) + 2*g.s
def N := 4*(2*g.tail+g.middle)-2*g.M

theorem complete (hp : g.p=3) (hq : g.q=3) (hs : g.s=2) (n : ℝ) :
    g.Q n = 584 + (n+3)*(-304+4*(g.v+g.y-g.u-g.x)) +
                pair (n+3)*(192+4*(g.u+g.x+g.v+g.y)) := by
  unfold Q X Y Z dd gd ve AA LL GG pairs triples splitArms leftCorner rightCorner
  rw [hp,hq,hs]
  unfold triple pair
  ring

theorem from_spins (hp : g.p=3) (hq : g.q=3) (hs : g.s=2) :
    g.Q 0 = 248 + 24*(g.v+g.y) := by
  rw [complete g hp hq hs]
  unfold pair
  ring

theorem from_walks (hp : g.p=3) (hq : g.q=3) (hs : g.s=2) (n : ℝ) :
    g.Q n = 584 + (n+3)*(120+g.N-6*g.M) + pair (n+3)*(14*g.M-952-g.N) := by
  rw [complete g hp hq hs]
  unfold N tail middle M leftCorner rightCorner
  rw [hp,hq,hs]
  ring

theorem from_fourth (hp : g.p=3) (hq : g.q=3) (hs : g.s=2) :
    g.Q 0 = 24*g.M-1912 := by
  rw [from_spins g hp hq hs]
  unfold M
  rw [hp,hq,hs]
  ring

/-- The given counts and the local scalar reduction imply the result
for every power n+3. In particular no fitting to Q(0) is used. -/
theorem spectral {V : Type*} [AddCommGroup V] [Module ℝ V]
    (H B : V →ₗ[ℝ] V) (v d e : V) (P : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (sym : ∀ a b, P a b = P b a) (adj : ∀ a b, P a (H b) = P (H a) b)
    (hdd : P d d = g.dd) (hgd : P (H v) d = g.gd)
    (hve : P v e = g.direct - g.low - g.twoEdges - g.LL)
    (hvb : P v (B v) = g.AA-g.LL) (hgg : P (H v) (H v) = g.GG) (n : ℕ) :
    Band188.coeff H B v d e P (n+3) = g.Q n := by
  rw [Band188.extract H B v d e P sym adj,hdd,hgd,hve,g.source_cancel,hvb,hgg]
  push_cast
  unfold Q X Y Z pair
  ring

end Patch

/-- Only five positive-distance values of the relative order-four row. -/
def Mof (a : ℕ → ℝ) := a 5 - 4*a 4 + 6*a 3 - 4*a 2 + a 1
def Nof (a : ℕ → ℝ) := 4*(a 4 - 3*a 3 + 3*a 2 - a 1) - 10*Mof a

theorem identify (a : ℕ → ℝ) (g : Patch) (c b d : ℝ)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ 5 →
      a j = c+b*j+d*j^2+g.M*((j:ℝ)+1)*j*(j-1)*(j-2)/24 +
         (2*g.tail+g.middle)*((j:ℝ)+1)*j*(j-1)/6) :
    Mof a = g.M ∧ Nof a = g.N := by
  unfold Nof Mof Patch.N
  rw [h 1 (by decide) (by decide),h 2 (by decide) (by decide),
      h 3 (by decide) (by decide),h 4 (by decide) (by decide),h 5 (by decide) (by decide)]
  push_cast
  constructor <;> ring

theorem closure (a : ℕ → ℝ) (g : Patch) (hp : g.p=3) (hq : g.q=3) (hs : g.s=2)
    (m : Mof a = g.M) (l : Nof a = g.N) (n : ℝ) :
    g.Q n = 584+(n+3)*(120+Nof a-6*Mof a)+pair (n+3)*(14*Mof a-952-Nof a) := by
  rw [m,l, g.from_walks hp hq hs]

theorem bulk (a : ℕ → ℝ) (g : Patch) (hp : g.p=3) (hq : g.q=3) (hs : g.s=2)
    (m : Mof a = g.M) (l : Nof a = g.N)
    (h1 : a 1 = 32) (h2 : a 2 = 238) (h3 : a 3 = 848)
    (h4 : a 4 = 2212) (h5 : a 5 = 4792) (n : ℝ) :
    g.Q n = 168*n^2+568*n+776 := by
  rw [closure a g hp hq hs m l]
  unfold Nof Mof pair
  rw [h1,h2,h3,h4,h5]
  ring

theorem five_to_zero (a : ℕ → ℝ) (g : Patch) (hp : g.p=3) (hq : g.q=3)
    (hs : g.s=2) (m : Mof a = g.M)
    (h1 : a 1 = 32) (h2 : a 2 = 238) (h3 : a 3 = 848)
    (h4 : a 4 = 2212) (h5 : a 5 = 4792) :
    g.Q 0 = 776 := by
  rw [g.from_fourth hp hq hs, ← m]
  unfold Mof
  rw [h1,h2,h3,h4,h5]
  norm_num

#print axioms Patch.source_cancel
#print axioms Patch.zero_all
#print axioms Patch.complete
#print axioms Patch.from_spins
#print axioms Patch.from_walks
#print axioms Patch.from_fourth
#print axioms Patch.spectral
#print axioms identify
#print axioms closure
#print axioms bulk
#print axioms five_to_zero

end
end Closure188
