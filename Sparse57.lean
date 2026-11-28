import Columns56
namespace Sparse57

abbrev Point := Int × Int × Int
def dirs : List Point := [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
def shift (a b : Point) : Point := (a.1+b.1,a.2.1+b.2.1,a.2.2+b.2.2)
def back (d : Point) : Point := (-d.1,-d.2.1,-d.2.2)
def code (d : Point) : Int := d.1+2*d.2.1+3*d.2.2
def keep (r : Int) (a : Point) := (r+code a)%7==0

theorem unique_neighbor : ∀ r : Fin 7,
    (dirs.filter (keep (r.val:Int))).length=(if r.val=0 then 0 else 1) := by native_decide

def walks (r : Int) : Nat → Point → List Point → Nat
  | 0,_,_ => 1
  | n+1,a,seen => (dirs.map (fun d =>
    let b := shift a d
    if keep r b || seen.contains b then 0 else walks r n b (b::seen))).sum
def counts (r : Nat) := dirs.map (fun d =>
  let prev := back d
  if keep r prev then 0 else walks r 8 (0,0,0) [(0,0,0),prev])

theorem cubic_counts :
    ((List.range 6).map (fun i => counts (i+1))) = [
    [0,50772,51272,51300,51322,50806], [50806,51322,0,50772,51300,51272],
    [51300,51272,51322,50806,0,50772], [51272,51300,50806,51322,50772,0],
    [51322,50806,50772,0,51272,51300], [50772,0,51300,51272,50806,51322]] := by
  native_decide

theorem eight_contract (t : ℝ) (ht : 0≤t) (hi : t≤1/4) :
    51322*t^8 ≤ 25661/32768 ∧ (25661:ℝ)/32768 < 1 := by
  have h := pow_le_pow_left ht hi 8
  constructor
  · norm_num at h ⊢
    linarith
  · norm_num

-- Lifetime of a deleted-vertex odds recursion never exceeds its vertex count.
-- Switching one neighboring field from -K to +K gives exactly this ratio.
theorem switch_field (p m r : ℝ) (hp : 0<p) (hm : 0<m) (hr : 0<r) :
    (r*p+m)/(p+r*m)=Columns56.odds r (p/m) := by
  unfold Columns56.odds
  have ha : p+r*m ≠ 0 := by positivity
  have hb : p/m+r ≠ 0 := by positivity
  field_simp [ha,hb,hm.ne']
end Sparse57

namespace Sparse57
-- GKS on neighboring spins supplies the pointwise premises for one seven-site cell.
theorem cell_chi (g t : ℝ) (sat : Fin 6 → ℝ) (ht : 0<t)
    (lo : ∀ i, t*g ≤ sat i) (hi : ∀ i, t*sat i ≤ g) :
    (1+6*t)*g ≤ g+∑ i, sat i ∧ g+∑ i, sat i ≤ (1+6/t)*g := by
  have l := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => lo i)
  have u := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (le_div_iff ht).mpr
    (show sat i*t ≤ g by rw [mul_comm]; exact hi i))
  simp at l u
  constructor
  · nlinarith
  · calc g+∑ i, sat i ≤ g+6*(g/t) := by linarith
         _ = _ := by ring

theorem density_bound (retained hidden : ℕ) (cover : hidden≤6*retained) :
    retained+hidden≤7*retained := by omega
end Sparse57
