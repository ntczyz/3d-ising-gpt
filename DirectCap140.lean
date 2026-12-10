import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace DirectCap140

abbrev Edge := Nat × Nat

def ground : List Nat := [0,1,2,3,4,5]
def edges : List Edge :=
  ground.bind fun i => (ground.filter fun j => i < j).map fun j => (i,j)

def incident (v : Nat) (e : Edge) : Bool := v == e.1 || v == e.2
def deg (v : Nat) (es : List Edge) : Nat := (es.filter (incident v)).length
def oddSize (es : List Edge) : Nat := (ground.filter fun v => deg v es % 2 == 1).length
def apart (e f : Edge) : Bool := !incident e.1 f && !incident e.2 f
def disjointPairs (e f g : Edge) : Nat :=
  (apart e f).toNat + (apart e g).toNat + (apart f g).toNat
def star (es : List Edge) : Bool := ground.any fun v => deg v es == 3

/-- The universe of a triple of graph edges has at most six vertices.
    This exhaustive signature table uses unordered simple edges. Each
    disjoint pair can be used as the two-edge matching preceding the hop. -/
theorem triple_classes :
    (edges.all fun e => edges.all fun f => edges.all fun g =>
      let es := [e,f,g]
      !(e != f && e != g && f != g && oddSize es == 4) ||
      disjointPairs e f g == (if star es then 0 else 2)) = true := by
  native_decide

/-- If an initial edge repeats a later edge, the residual odd support has
    two vertices. This excludes all repeated-edge histories from B42² e. -/
theorem repetitions :
    (edges.all fun e => edges.all fun f =>
      (oddSize [e,e,f] == 2) && (oddSize [e,f,e] == 2)) = true := by
  native_decide

theorem cap_at_resonance (b L : ℚ) :
    b + (-1/2)*(L+3*b) + (-1/2)^2*(2*L) = -b/2 := by ring

theorem effective_cap (b s : ℚ) :
    -b/2 + (1/4)*(2*(b-s)) = -s/2 := by ring

theorem rearrange (x b c m p z d r : ℚ) :
    x*(b*(p^2+2*c*m*r)+b^2*(2*c*z*p+c^2*d)+b^3*c^2*z^2) =
      (x*b)*((p+(b*c)*z)^2+2*c*m*r+(b*c)*c*d) := by ring

/-- Multiply the expansion of the repeated four-bond core by 1+u
    before evaluating. Here z=A₄M, p is the next cap, and d is
    the unscaled matrix element M·(C₄)₂·M. -/
theorem square_completion (u m p z d r : ℚ)
    (h : 1-u ≠ 0) (j : 1+u ≠ 0) :
    let c := (1+u)/(1-u)
    let b := u^2/((1-u)*(1+u))
    let g := u^2/(1-u)^2
    (1+u)*(b*(p^2+2*c*m*r)+b^2*(2*c*z*p+c^2*d)+b^3*c^2*z^2) =
      u^2/(1-u)*((p+g*z)^2+2*c*m*r+g*c*d) := by
  have one : (1+u)*(u^2/((1-u)*(1+u))) = u^2/(1-u) := by
    field_simp
    ring
  have two : (u^2/((1-u)*(1+u)))*((1+u)/(1-u)) = u^2/(1-u)^2 := by
    field_simp
    ring
  dsimp only
  rw [rearrange, one, two]

theorem per_support (s : ℚ) :
    ((-1:ℚ)^2/(1-(-1:ℚ))) * (-s/2)^2 = s^2/8 := by ring

theorem bulk_star_count (v : ℚ) (hv : v=4) : v / 8 = 1/2 := by
  subst v
  norm_num

/-- A cap of degree two carries an extra longitudinal zero. Every other
    cap has degree at least three. Each internal insertion costs one edge. -/
theorem pole_budget (left right p excess zerosL zerosR : ℕ)
    (l : 3 ≤ left+zerosL) (r : 3 ≤ right+zerosR) :
    p + 1 + 5 ≤ left+right+p+excess+zerosL+zerosR := by omega

theorem sharp_budget (left right excess zerosL zerosR : ℕ)
    (l : 3 ≤ left+zerosL) (r : 3 ≤ right+zerosR)
    (s : left+right+excess+zerosL+zerosR=6) :
    left+zerosL=3 ∧ right+zerosR=3 ∧ excess=0 := by omega

/-- Recombining the four possible placements of the endpoint hops holds
    in a noncommutative semiring, so it applies to the matrix propagator. -/
theorem dress_all_orders {R : Type*} [Semiring R] (x z a y w : R) (n : ℕ) :
    (x+z*a) * a^n * (y+a*w) =
    (x*a^n*y + x*a^(n+1)*w) + (z*a^(n+1)*y + z*a^(n+2)*w) := by
  have left : (x+z*a)*a^n = x*a^n+z*a^(n+1) := by
    rw [add_mul, mul_assoc, ← pow_succ']
  rw [left, add_mul, mul_add, mul_add]
  simp only [pow_succ, mul_assoc]

abbrev Site := ℤ × ℤ
def neigh (v : Site) : List Site :=
  [(v.1+1,v.2),(v.1-1,v.2),(v.1,v.2+1),(v.1,v.2-1)]
def origin : Site := (0,0)
def starsAtZero : List (List Site) :=
  (neigh origin).map fun missing => origin :: (neigh origin).filter (· != missing)

/-- One actual horizontal edge moves precisely one occupied site to an
    unoccupied nearest neighbor. No bounding box or periodic wrapping. -/
def hops (q : List Site) : List (List Site) :=
  q.bind fun x => ((neigh x).filter fun y => !q.contains y).map fun y => y :: q.erase x
def isStar (q : List Site) : Bool :=
  q.any fun c => q.all fun x => x == c || (neigh c).contains x
def twoHopStars (q : List Site) : Nat :=
  (((hops q).bind hops).filter isStar).length

theorem four_orientations :
    starsAtZero.map twoHopStars = [17,17,17,17] := by decide

theorem eighth_value :
    (1/4 : ℚ) * ((starsAtZero.map twoHopStars).foldl (·+·) 0 : ℕ) = 17 := by
  rw [four_orientations]
  norm_num [List.foldl]

#print axioms triple_classes
#print axioms repetitions
#print axioms cap_at_resonance
#print axioms effective_cap
#print axioms square_completion
#print axioms per_support
#print axioms bulk_star_count
#print axioms pole_budget
#print axioms sharp_budget
#print axioms dress_all_orders
#print axioms four_orientations
#print axioms eighth_value
end DirectCap140
