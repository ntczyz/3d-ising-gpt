import Local79
namespace Cap80

-- Terms are a six-site source mask and an edge count. Keeping duplicates counts multiplicity.
abbrev Tm := Nat × Nat
def triple (a b c : Nat) (odd : Bool) : List Tm :=
  if odd then [(a,1),(b,1),(c,1),(a+b+c,3)]
  else [(0,0),(a+b,2),(a+c,2),(b+c,2)]
def join (l r : List Tm) : List Tm := l.bind (fun a =>
  r.map (fun b => (Nat.xor a.1 b.1,a.2+b.2)))
def low (odd : Bool) := join (join (triple 1 8 16 odd) (triple 2 8 32 odd))
  (triple 4 16 32 false)
def upper := ([9,17,10,34,20,36] : List Nat).foldl (fun l m =>
  join l [(0,0),(m,2)]) (triple 8 16 32 false)
def hist (terms : List Tm) (s : Nat) : Array Nat := Id.run do
  let mut a := Array.mkArray 28 0
  for (m,k) in terms do
    if m==s then a := a.set! k (a[k]!+1)
  return a
def sparse (l : List Tm) := l.foldl (fun (a : Array Nat) p => a.set! p.1 p.2)
  (Array.mkArray 28 0)
def den := sparse [(0,1),(4,9),(6,16),(8,51),(10,114),(12,107),(14,132),(16,72),(18,10)]
def num := sparse [(2,1),(4,6),(6,21),(8,56),(10,95),(12,134),(14,111),(16,76),(18,12)]
theorem physical_cap :
    hist (join (low false) upper) 0 = den ∧ hist (join (low true) upper) 0 = num := by
  native_decide
theorem six_feedback :
    hist (low true) 63 = sparse [(6,2)] ∧ hist (low false) 63 = sparse [(6,2)] ∧
    hist upper 63 = sparse [(6,2),(8,6)] := by native_decide

def ev (t : ℚ) (a : Array Nat) := a.foldr (fun (k : Nat) (s : ℚ) => (k:ℚ)+t*s) 0
abbrev contracts (t d : ℚ) := let x := t^2*d
  ((119/25:ℚ)*t)^4*(1+x)^2 < (1+3*x)^3
theorem benchmark :
    let t : ℚ := 211/1000
    contracts t (ev t num / ev t den) ∧
    ¬ contracts t ((t^2+4*t^4+3*t^6)/(1+3*t^4+4*t^6)) := by native_decide

-- Conditional independence given the other sites bounds the product of the two tip means.
def tipBound (t : ℚ) := ((3*t+t^3)/(1+3*t^2))^2
theorem ceiling :
    let t : ℚ := 5/23
    let x := t^2*tipBound t
    1+2*x < 119/25*t ∧ 1+3*x < (119/25*t)^2 := by native_decide

theorem shared_tip (a b s t : ℝ) (hs : s^2=1) (ha : a^2=1) (hb : b = -a) :
    (1+t*a*s)*(1+t*b*s) = 1-t^2 := by
  rw [hb]
  calc
    _ = 1-t^2*a^2*s^2 := by ring
    _ = _ := by rw [ha,hs]; ring

theorem ratio_loss (N D z : ℝ) :
    (N+z)*D-N*(D+z)=z*(D-N) := by ring
theorem apex (a b c t : ℝ) :
    ((1+t*a)*(1+t*b)*(1+t*c)+(1-t*a)*(1-t*b)*(1-t*c))/2 =
      1+t^2*(a*b+a*c+b*c) := by ring
theorem disagreement (t : ℝ) :
    (1+9*t^4+16*t^6+51*t^8+114*t^10+107*t^12+132*t^14+72*t^16+10*t^18) -
    (t^2+6*t^4+21*t^6+56*t^8+95*t^10+134*t^12+111*t^14+76*t^16+12*t^18) =
    (1-t^2)^3*(2*t^6+t^2+1)*(t^6+5*t^4+t^2+1) := by ring
theorem cost_compare (x : ℝ) (hx : 0 ≤ x) (h : x ≤ 1) :
    (1+x)^2 ≤ 1+3*x := by nlinarith [mul_nonneg hx (sub_nonneg.mpr h)]
theorem grouped_bound (A B : ℝ) (hB : 0 ≤ B)
    (h : B ≤ A^2) (j k : ℕ) :
    (A^2*B)^(4*j+k) ≤ (A^(2*j+k)*B^j)^4 := by
  have hk := pow_le_pow_left hB h k
  calc
    _ = (A^2*B)^(4*j)*(A^2)^k*B^k := by rw [pow_add,mul_pow]; ring
    _ ≤ (A^2*B)^(4*j)*(A^2)^k*(A^2)^k := by
      apply mul_le_mul_of_nonneg_left hk
      positivity
    _ = _ := by simp only [pow_add,pow_mul,mul_pow]; ring
end Cap80
