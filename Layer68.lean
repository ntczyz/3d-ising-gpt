import Shell67
namespace Layer68

-- Split the empty-source contribution in the exact Gram eigen-equation.
theorem source_split (l norm s k : ℝ) (hn : l ≠ 0)
    (e : 1 = 1/l + norm/l + s/l^2 + k/l^3) :
    l = 1+norm+s/l+k/l^2 := by
  calc
    l = l*(1/l+norm/l+s/l^2+k/l^3) := by rw [←e,mul_one]
    _ = _ := by field_simp [hn]; ring

theorem sixth_log (s b h p r t : ℚ) :
    (h+2*r+t-s*p) - s*(b+p) + s^3/3 =
      h+2*r+t-2*s*p-s*b+s^3/3 := by ring

-- Planar bond-shift in algebraic high-temperature variables.
theorem shifted_bond (x : ℝ) (v : ℝ) (hv : v^2 = 1) :
    (1+x*v)^2 = (1+x^2)+2*x*v := by linear_combination x^2*hv

-- Walsh expansion of the extensive dimer vector for arbitrary matchings.
def waves (x : ℝ) : List ℝ → List ℝ
  | [] => [1]
  | s::rest => let a := waves x rest; a ++ a.map (fun b => x*s*b)
theorem product_wave (x : ℝ) (l : List ℝ) :
    (waves x l).sum = (l.map (fun s => 1+x*s)).prod := by
  induction l with
  | nil => simp [waves]
  | cons a l ih =>
    simp only [waves, List.sum_append, List.map_cons, List.prod_cons]
    have scale : ∀ L : List ℝ, (L.map (fun b => x*a*b)).sum=x*a*L.sum := by
      intro L
      induction L with
      | nil => simp
      | cons b L h => simp [h,mul_add]
    rw [scale,ih]; ring

-- Physical 64-state spin transfer; no planar-correlation jet input.
open Wall61 (ns walls)
def pc (s : Nat) := ((List.range 6).filter (fun j => s.testBit j)).length
def coeff (h k : Nat) : Int := ((List.range (k+1)).map (fun j =>
  (-1:Int)^j * (Nat.choose h j : Int) * (Nat.choose (6-h) (k-j) : Int))).sum
def sixthAt (layers : Nat) : ℚ := Id.run do
  let ws := (ns.map (fun s => (2:Int)^(7-walls s))).toArray
  let pol := ((List.range 7).map (fun h => ((List.range 7).map (coeff h)).toArray)).toArray
  let mut v := ws.map (fun w => #[w,0,0,0,0,0,0])
  for _ in List.range (layers-1) do
    let old := v
    v := (ns.map (fun s => ((List.range 7).map (fun k => ws.get! s *
      (ns.map (fun u => ((List.range (k+1)).map (fun a =>
        (pol.get! (pc (s ^^^ u))).get! a*(old.get! u).get! (k-a))).sum)).sum)).toArray)).toArray
  let jet := fun k => (((ns.map (fun s => (v.get! s).get! k)).sum : Int) : ℚ) /
    (ws.toList.sum : ℚ)^layers
  return jet 6 - jet 2 * jet 4 + jet 2^3/3
theorem true_six : sixthAt 5 - sixthAt 4 =
    353626395110647183 / 93518691639082083 := by native_decide
end Layer68
