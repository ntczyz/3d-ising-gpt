import Dressed69

namespace Collective70
-- Exact remainder after m applications of the non-vacuum feedback,
-- valid without commuting the feedback with the right-hand source.
theorem feedback_tail {R : Type*} [Ring R] (B a v : R) (h : v=a+B*v) (m : ℕ) :
    v = (Finset.range m).sum (fun j => B^j*a)+B^m*v := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      v = (Finset.range m).sum (fun j => B^j*a)+B^m*v := ih
      _ = (Finset.range (m+1)).sum (fun j => B^j*a)+B^(m+1)*v := by
        conv_lhs => rhs; rhs; rw [h]
        rw [mul_add,Finset.sum_range_succ,pow_succ, mul_assoc, add_assoc]
-- For a normalized trial the spectral expectation of (lambda-X)(b-X)
-- is nonnegative when every eigenvalue except lambda is <= b.
theorem temple (theta lam b var : ℝ) (h : b < theta)
    (sign : 0 ≤ var - (lam-theta)*(theta-b)) :
    lam ≤ theta + var/(theta-b) := by
  have h' := (le_div_iff (sub_pos.mpr h)).mpr (show (lam-theta)*(theta-b) ≤ var by linarith)
  linarith

def lattice (r c : Nat) := ((List.range (r*c)).bind (fun i =>
  (if i%c+1<c then [(i,i+1)] else []) ++ (if i+c<r*c then [(i,i+c)] else [])))
def cert (r c a d : Nat) (poly : Array ℚ) (b lo hi : ℚ) : Bool := Id.run do
  let n := r*c
  let states := List.range (2^n)
  let es := lattice r c
  let ws : Array Nat := (states.map (fun s =>
    let k := (es.filter (fun e => s.testBit e.1 != s.testBit e.2)).length
    a^k*d^(es.length-k))).toArray
  let z := ws.toList.sum
  let den := z * (a+d)^n
  let mut mu : Array ℚ := #[1,1]
  let mut v := ws
  for i in List.range 9 do
    for j in List.range n do
      let old := v
      v := (states.map (fun s => 2*d*old.get! s + 2*a*old.get! (s ^^^ 2^j))).toArray
    v := (states.map (fun s => v.get! s * ws.get! s)).toArray
    mu := mu.push ((v.toList.sum : ℚ)/(z * den^(i+1) : ℕ))
  let kernel : Array Nat := (states.map (fun mask =>
    let j := ((List.range n).filter (fun k => mask.testBit k)).length
    ((2*d)^(n-j)*(2*a)^j+(2*d)^j*(2*a)^(n-j))^2)).toArray
  let trace := (states.map (fun s => ws.get! s * (states.map (fun t =>
    ws.get! t * kernel.get! (s ^^^ t))).sum)).sum
  let tr2 : ℚ := (trace : ℚ)/(4*den^2 : ℕ)
  let quad := fun k => ((List.range 5).map (fun i => ((List.range 5).map (fun j =>
    poly.get! i * poly.get! j * mu.get! (i+j+k))).sum)).sum
  let g := quad 0
  let theta := quad 1/g
  let var := quad 2/g-theta^2
  return g>0 && b>0 && tr2-2*mu.get! 3+(mu.get! 2)^2 < b^2 &&
    theta>b && var≥0 && lo<theta && theta+var/(theta-b)<hi

theorem actual_2x3 : cert 2 3 1 2
    #[-45546098936,3776918076413,-77586658728892,525712760752809,-1000000000000000]
    (516/1000) (1190379261238/10^12) (1190379261242/10^12) = true := by native_decide

theorem actual_2x4 : cert 2 4 1 2
    #[-98551059731,7269322449236,-131605024771404,707440030934135,-1000000000000000]
    (807/1000) (1318743034798/10^12) (1318743034902/10^12) = true := by native_decide

theorem actual_3x3 : cert 3 3 1 2
    #[-133967868471,9121090687947,-143898541056745,750761906698992,-1000000000000000]
    (991/1000) (1477008687417/10^12) (1477008687608/10^12) = true := by native_decide
theorem near_3x3 : cert 3 3 9 14
    #[-1913081632,327053810480,-15088563421975,232098154279945,-1000000000000000]
    (322/1000) (103944974008368/10^14) (103944974008370/10^14) = true := by native_decide
end Collective70
