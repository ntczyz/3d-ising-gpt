import Shell81
namespace Boundary82

def side := ((Shell81.parents 3).enum.filter (fun x => Shell81.pc x.2 == 2)).map
  (fun x => 2^x.1) |>.sum
def interior := ((Shell81.parents 3).enum.filter (fun x => Shell81.pc x.2 == 3)).map
  (fun x => 2^x.1) |>.sum
def multiplicities : Array Nat := Id.run do
  let mut a := Array.mkArray 4 0
  for b in [:32768] do
    if Shell81.pc b%2==0 && 8 ≤ Shell81.pc (Nat.land b side) then
      let l := Shell81.pc (Nat.land b interior)
      a := a.set! l (a[l]!+1)
  return a
theorem sectors : multiplicities = #[40,120,120,40] := by native_decide

theorem local_factors (t : ℝ) :
    ((1+t)^3+(1-t)^3)/2 = 1+3*t^2 ∧
    ((1+t)^3-(1-t)^3)/2 = t*(3+t^2) ∧
    ((1+t)^2*(1-t)+(1-t)^2*(1+t))/2 = 1-t^2 ∧
    ((1+t)^2*(1-t)-(1-t)^2*(1+t))/2 = t*(1-t^2) := by
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem two_coordinates (t : ℝ) (h0 : 0<t) (h1 : t<1) :
    (1-t^2)/(3+t^2) < (1-t^2)/(1+3*t^2) := by
  apply (div_lt_div_iff (by positivity) (by positivity)).2
  have h : 0<1-t := by linarith
  nlinarith [sq_pos_of_pos (show 0 < (1-t)*(1+t) by positivity)]

theorem two_leg (t : ℝ) (h0 : 0≤t) (h1 : t≤1) (a b v : ℝ)
    (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) (hv : v=1 ∨ v= -1) :
    |t*v*(a+b)| * (1+t^2) ≤ 2*t*(1+t^2*a*b) := by
  have h : 0 ≤ 1-t^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0≤1+t by linarith)]
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hv with rfl|rfl <;>
    norm_num [abs_mul,abs_of_nonneg h0] <;> nlinarith [mul_nonneg h0 h]

theorem uniform_small (t : ℝ) (h0 : 0≤t) (h : t≤3/5) :
    2*t/(1+t^2) ≤ 8/9 := by
  apply (div_le_iff (by positivity)).2
  nlinarith [mul_nonneg (show 0≤3/5-t by linarith) (show 0≤6-2*t by linarith)]

theorem uniform_large (t : ℝ) (h : (3/5:ℝ)≤t) :
    1/(1+t^4) ≤ 8/9 := by
  apply (div_le_iff (by positivity)).2
  have e := pow_le_pow_left (show (0:ℝ)≤3/5 by norm_num) h 4
  nlinarith

-- A plaquette spans u, u+ei, u+ej and u+ei+ej for distinct axes i,j.
-- Only u+ei and u+ej have their incoming parity changed. With zero z at u,
-- u+ei is a side port while u+ej is interior when j is the z axis.
theorem side_pivot (x y : ℕ) (hx : 0<x) (hy : 0<y) (hxy : 3≤x+y) :
    (1<x ∧ 0<x-1 ∧ 0<y) ∨ (1<y ∧ 0<x ∧ 0<y-1) := by omega

theorem uniform_tail_arithmetic : ((17/9 : ℚ)^20 / 2^19) < 1 := by norm_num
theorem source_probability (odd even full u : ℝ)
    (hp : 0<full) (hu : 0≤u) (he : even ≤ full) (ho : odd ≤ u*even) :
    odd/full ≤ u := by
  apply (div_le_iff hp).2
  nlinarith [mul_nonneg hu (sub_nonneg.mpr he)]

open scoped BigOperators
theorem switch_mass {ι : Type*} [DecidableEq ι] (a b : Finset ι)
    (flip : ι → ι) (hinj : Function.Injective flip) (w : ι → ℝ) (r : ℝ)
    (hn : ∀ i, 0 ≤ w i) (maps : ∀ i ∈ a, flip i ∈ b)
    (cost : ∀ i ∈ a, r*w i ≤ w (flip i)) :
    r*(∑ i ∈ a, w i) ≤ ∑ i ∈ b, w i := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ a, w (flip i) := Finset.sum_le_sum cost
    _ = ∑ i ∈ a.image flip, w i := by
      rw [Finset.sum_image (fun x _ y _ e => hinj e)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (by intro x hx; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx; exact maps i hi)
      (fun i _ _ => hn i)

theorem generating_bound {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (mass : Finset ι → ℝ) (x u : ℝ) (hx : 0≤x)
    (h : ∀ a ∈ s.powerset, mass a ≤ u^a.card) :
    ∑ a ∈ s.powerset, x^a.card * mass a ≤ (1+x*u)^s.card := by
  calc
    _ ≤ ∑ a ∈ s.powerset, (x*u)^a.card := by
      apply Finset.sum_le_sum
      intro a ha
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (h a ha) (pow_nonneg hx _)
    _ = _ := by
      have e := Finset.prod_add (fun _ : ι => x*u) (fun _ : ι => (1:ℝ)) s
      simpa [add_comm] using e.symm

theorem cutoff_constants :
    let t : ℚ := 11/50
    let a := 2*t/(1+t^2)
    a*((3*t+t^3)/(1+3*t^2)) ≤ 1/4 ∧ a*(2*a/(1+a^2)) ≤ 3/10 ∧
    (9/8 : ℚ)^3/(3/2)=243/256 ∧
    (23/20 : ℚ)^5/(3/2)^2 < 1 ∧ (5/3 : ℚ)^5/(2/3)^2 < 32 := by native_decide

def cuts (p : List Nat) (s v : Nat) :=
  (p.enum.map (fun (i,m) => let k := Shell81.pc (Nat.land s m)
                             if v.testBit i then Shell81.pc m-k else k)).sum
def clamped (v : Nat) : ℚ := Id.run do
  let mut n : Int := 0
  let mut z : Nat := 0
  let a := Shell81.parents 1
  let b := Shell81.parents 2
  for s in [:8] do
    for r in [:64] do
      let k := cuts a s r + cuts b r v
      let w := 9^k*14^(27-k)
      z := z+w
      n := n+(if s.testBit 0 == s.testBit 1 then (w:Int) else -(w:Int))
  return (n:ℚ)/(z:ℚ)
theorem clamped_physical :
    let id := (DeepCap80.level 3).indexOf (1,1,1)
    clamped 0 = 454388340881488225/2727369179590031041 ∧
    clamped (2^id) = 10675467365725/110363237143741 := by native_decide
end Boundary82
