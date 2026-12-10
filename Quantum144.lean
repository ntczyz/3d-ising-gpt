import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Quantum144
variable {I : Type*} [Fintype I]

section PhysicalFlips
variable {V : Type*}
abbrev Bond (V : Type*) := (V → V) × ℝ
def flip (e : Bond V) (f : V → ℝ) (s : V) := f s+e.2*f (e.1 s)
def doubled (e : Bond V) (f : V → ℝ) (s : V) := (1+e.2^2)*f s+2*e.2*f (e.1 s)

theorem flip_twice (e : Bond V) (he : Function.Involutive e.1) (f : V → ℝ) :
    flip e (flip e f)=doubled e f := by
  funext s
  simp only [flip,doubled,he s]
  ring

theorem flips_commute (a b : Bond V) (hab : Function.Commute a.1 b.1)
    (f : V → ℝ) : flip a (flip b f)=flip b (flip a f) := by
  funext s
  simp only [flip, hab s]
  ring

def horiz (edges : List (Bond V)) (f : V → ℝ) := edges.foldr flip f
def fullHoriz (edges : List (Bond V)) (f : V → ℝ) := edges.foldr doubled f

theorem pass (a : Bond V) (edges : List (Bond V))
    (comm : ∀ b∈edges, Function.Commute a.1 b.1) (f : V → ℝ) :
    flip a (horiz edges f)=horiz edges (flip a f) := by
  induction edges with
  | nil => rfl
  | cons b bs ih =>
    change flip a (flip b (horiz bs f))=flip b (horiz bs (flip a f))
    rw [flips_commute a b (comm b (by simp)), ih (fun z hz => comm z (by simp [hz]))]

theorem exact_doubled_list (edges : List (Bond V))
    (inv : ∀ a∈edges, Function.Involutive a.1)
    (comm : ∀ a∈edges, ∀ b∈edges, Function.Commute a.1 b.1) (f : V → ℝ) :
    horiz edges (horiz edges f)=fullHoriz edges f := by
  induction edges with
  | nil => rfl
  | cons a es ih =>
    have ha := inv a (by simp)
    have hc : ∀ b∈es, Function.Commute a.1 b.1 := fun b hb =>
      comm a (by simp) b (by simp [hb])
    change flip a (horiz es (flip a (horiz es f)))=doubled a (fullHoriz es f)
    rw [←pass a es hc (horiz es f),flip_twice a ha,
      ih (fun b hb => inv b (by simp [hb]))
         (fun b hb c hcc => comm b (by simp [hb]) c (by simp [hcc]))]
end PhysicalFlips

def dot (v w : I → ℝ) := ∑ i, v i*w i
def sqNorm (v : I → ℝ) := ∑ i, (v i)^2
def act (a : I → I → ℝ) (v : I → ℝ) (i : I) := ∑ j, a i j*v j

theorem transpose_dot (a : I → I → ℝ) (v w : I → ℝ) :
    dot w (act a v)=dot (act (fun i j => a j i) w) v := by
  unfold dot act
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem left_gain (a : I → I → ℝ) (l : I → ℝ) (μ : ℝ)
    (eig : ∀ i, act (fun i j => a j i) l i=μ*l i) :
    sqNorm (act a l)=μ^2*sqNorm l+sqNorm (fun i => act a l i-μ*l i) := by
  have cross : dot l (act a l)=μ*sqNorm l := by
    rw [transpose_dot]
    unfold dot sqNorm
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [eig]; ring)
  have expansion : sqNorm (fun i => act a l i-μ*l i) =
      sqNorm (act a l)-2*μ*dot l (act a l)+μ^2*sqNorm l := by
    unfold sqNorm dot
    simp only [Finset.mul_sum, ←Finset.sum_sub_distrib, ←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [expansion,cross]
  ring

theorem rayleigh_gain (a : I → I → ℝ) (l : I → ℝ) (μ Λ : ℝ)
    (eig : ∀ i, act (fun i j => a j i) l i=μ*l i)
    (variational : ∀ y, sqNorm (act a y)≤Λ*sqNorm y) (i : I) :
    (act a l i-μ*l i)^2 ≤ (Λ-μ^2)*sqNorm l := by
  have each : (act a l i-μ*l i)^2≤sqNorm (fun j => act a l j-μ*l j) := by
    exact Finset.single_le_sum (fun j _ => sq_nonneg (act a l j-μ*l j)) (Finset.mem_univ i)
  have hb := variational l
  rw [left_gain a l μ eig] at hb
  nlinarith

theorem commutator_at (q : I → I → ℝ) (p l : I → ℝ) (μ : ℝ)
    (eig : ∀ i, act (fun i j => p i*q i j) l i=μ*l i) (i : I) :
    μ*l i-act (fun i j => q i j*p j) l i =
      ∑ j, (p i-p j)*q i j*l j := by
  rw [←eig i]
  unfold act
  rw [←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem strict_vacuum_gain (q : I → I → ℝ) (p l : I → ℝ)
    (μ Λ : ℝ) (o e : I) (sym : ∀ i j, q i j=q j i)
    (eig : ∀ i, act (fun i j => p i*q i j) l i=μ*l i)
    (variational : ∀ y, sqNorm (act (fun i j => q i j*p j) y)≤Λ*sqNorm y)
    (pmax : ∀ j, p j≤p o) (ql : ∀ j, 0≤q o j) (hl : ∀ j, 0≤l j)
    (pt : p e<p o) (qt : 0<q o e) (lt : 0<l e) : μ^2<Λ := by
  have transEig : ∀ i, act (fun i j => q j i*p i) l i=μ*l i := by
    intro i
    rw [←eig i]
    exact Finset.sum_congr rfl (fun j _ => by dsimp; rw [sym j i]; ring)
  have ray := rayleigh_gain (fun i j => q i j*p j) l μ Λ transEig variational o
  have comm := commutator_at q p l μ eig o
  have pos : 0 < ∑ j, (p o-p j)*q o j*l j :=
    lt_of_lt_of_le (mul_pos (mul_pos (sub_pos.mpr pt) qt) lt)
      (Finset.single_le_sum (fun j _ => mul_nonneg
        (mul_nonneg (sub_nonneg.mpr (pmax j)) (ql j)) (hl j)) (Finset.mem_univ e))
  have n0 : 0 ≤ sqNorm l := Finset.sum_nonneg (fun i _ => sq_nonneg (l i))
  by_contra! h
  have nonpos := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) n0
  have nonzero : act (fun i j => q i j*p j) l o-μ*l o ≠ 0 := by linarith
  exact (not_lt_of_ge (ray.trans nonpos)) (sq_pos_of_ne_zero nonzero)

theorem bond_ratio (t a b : ℝ) (ht : 0≤t) (h1 : t≤1) (hb : 0≤b) :
    t*(a+t*b)≤b+t*a := by
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr h1) (show 0≤1+t by linarith)) hb
  nlinarith

theorem halfstep_neighbor (q : I → I → ℝ) (p l : I → ℝ) (o e : I)
    (μ t : ℝ) (hμ : 0<μ) (hl : ∀ j, 0≤l j) (hp : 0≤p e)
    (vac : ∑ j, q o j*l j=μ*l o) (row : p e*(∑ j, q e j*l j)=μ*l e)
    (ratio : ∀ j, t*q o j≤q e j) :
    p e*t*l o≤l e := by
  have gain : t*(∑ j, q o j*l j)≤∑ j, q e j*l j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => by
      simpa only [←mul_assoc] using mul_le_mul_of_nonneg_right (ratio j) (hl j))
  have total := mul_le_mul_of_nonneg_left gain hp
  rw [vac,row] at total
  exact (mul_le_mul_left hμ).mp (by calc
    μ*(p e*t*l o) = p e*(t*(μ*l o)) := by ring
    _ ≤ _ := total)

theorem mass_square (l : I → ℝ) (hl : ∀ j, 0≤l j) :
    sqNorm l≤(∑ j, l j)^2 := by
  unfold sqNorm
  calc
    _ ≤ ∑ j, l j*(∑ i, l i) := Finset.sum_le_sum (fun j _ => by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun i _ => hl i) (Finset.mem_univ j)) (hl j))
    _ = _ := by rw [←Finset.sum_mul,pow_two]

theorem vacuum_mass (q : I → I → ℝ) (l : I → ℝ) (o : I) (m μ L : ℝ)
    (qmin : ∀ j, m≤q o j) (hl : ∀ j, 0≤l j) (upper : μ≤L)
    (vac : ∑ j, q o j*l j=μ*l o) : m*(∑ j, l j)≤L*l o := by
  calc
    _ ≤ ∑ j, q o j*l j := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (qmin j) (hl j))
    _ ≤ _ := by rw [vac]; exact mul_le_mul_of_nonneg_right upper (hl o)

/-- Combine the vacuum-row estimate with the Rayleigh inequality. Here
mass is the positive vector's one-norm and n its squared two-norm. -/
theorem vector_free (m score L l₀ mass n r Δ : ℝ)
    (hm : 0≤m) (hscore : 0≤score) (hl : 0≤l₀)
    (hmass : 0≤mass) (hn : 0<n) (h1 : n≤mass^2)
    (h2 : m*mass≤L*l₀) (h3 : score*l₀≤r) (h4 : r^2≤Δ*n) :
    (m*score)^2≤L^2*Δ := by
  have h2s := mul_self_le_mul_self (mul_nonneg hm hmass) h2
  have h3s := mul_self_le_mul_self (mul_nonneg hscore hl) h3
  apply (mul_le_mul_right hn).mp
  calc
    (m*score)^2*n ≤ (m*score)^2*mass^2 :=
      mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ = score^2*((m*mass)*(m*mass)) := by ring
    _ ≤ score^2*((L*l₀)*(L*l₀)) := mul_le_mul_of_nonneg_left h2s (sq_nonneg _)
    _ = L^2*((score*l₀)*(score*l₀)) := by ring
    _ ≤ L^2*(r*r) := mul_le_mul_of_nonneg_left h3s (sq_nonneg _)
    _ ≤ _ := by
      have f := mul_le_mul_of_nonneg_left h4 (sq_nonneg L)
      nlinarith only [f]

/-- Two possible even-port states on a single honest horizontal bond. -/
theorem one_bond (c s p μ ν Λ : ℝ) (sum : μ+ν=c*(1+p))
    (prod : μ*ν=p*(c^2-s^2))
    (full : Λ^2-(1+p^2)*(c^2+s^2)*Λ+p^2*(c^2-s^2)^2=0) :
    (Λ-μ^2)*(Λ-ν^2)=(1-p)^2*s^2*Λ := by
  have hs : μ^2+ν^2=c^2*(1+p)^2-2*p*(c^2-s^2) := by
    calc
      _ = (μ+ν)^2-2*(μ*ν) := by ring
      _ = _ := by rw [sum,prod]; ring
  calc
    _ = Λ^2-(μ^2+ν^2)*Λ+(μ*ν)^2 := by ring
    _ = _ := by rw [hs,prod]; nlinarith only [full]

#print axioms left_gain
#print axioms exact_doubled_list
#print axioms rayleigh_gain
#print axioms strict_vacuum_gain
#print axioms bond_ratio
#print axioms halfstep_neighbor
#print axioms vacuum_mass
#print axioms vector_free
#print axioms one_bond
end Quantum144
