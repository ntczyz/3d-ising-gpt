import Interface74

namespace Cut75

-- The common denominator is 1+t*h_e after the missing edge is restored.
theorem restore (s se t : ℝ) : s+t*se-t*(se+t*s)=(1-t^2)*s := by ring

theorem paired (s se t : ℝ) :
    (s+t*se)^2=s^2+2*t*s*se+t^2*se^2 := by ring

-- Arbitrarily many deleted bonds. Shifting the source toggles both endpoints.
def shifted (f : Nat → ℝ) (edges : List (Nat × ℝ)) (s : Nat) : ℝ :=
  match edges with
  | [] => f s
  | (e,t)::es => shifted f es s + t*shifted f es (Nat.xor s e)

theorem restore_edges (f : Nat → ℝ)
    (h : ∀ s e, f (Nat.xor s e) = f s * f e)
    (es : List (Nat × ℝ)) (s : Nat) :
    shifted f es s = f s * (es.map (fun p => 1+p.2*f p.1)).prod := by
  induction es generalizing s with
  | nil => simp [shifted]
  | cons p es ih =>
    rcases p with ⟨e,t⟩
    simp only [shifted, ih, h, List.map_cons, List.prod_cons]
    ring

def raw : Array Nat := Id.run do
  let mut c := Array.mkArray 512 0
  for (s,_,w) in Interface74.graphs do
    c := c.set! s (c[s]!+w)
  return c

def pairSources := (List.range 512).filter (fun s => Interface74.bits s == 2)

def jet (c : Array Nat) (s : Nat) : Nat × Nat :=
  (c[0]!*c[s]!, (pairSources.map (fun a => c[a]!*c[Nat.xor a s]!)).sum)

def coeff (c : Array Nat) (s r : Nat) : ℤ :=
  let (a,b) := jet c s
  let (h,k) := jet c r
  (a : ℤ)*k + (b : ℤ)*h

def gap (c : Array Nat) (i j k l : Nat) : ℤ :=
  coeff c (i+j+k+l) 0 - coeff c (i+j) (k+l) +
  coeff c (i+k) (j+l) - coeff c (i+l) (j+k)

def boundary : List Nat := [1,2,4,32,256,128,64,8]

theorem all_quartets :
    (boundary.sublistsLen 4).all (fun q => match q with
      | [i,j,k,l] => decide (0 < gap raw i j k l)
      | _ => false) = true := by native_decide

theorem corners :
    gap raw 1 4 256 64 * 33744067434735169346877093576958561 =
      (raw[0]! : ℤ)^4 * 29922930347535114583050000000000 := by native_decide

-- Unnormalized current masses for the three pair partitions and the all-connected case.
theorem switching_gap (ab ac ad all : ℝ) :
    (ab+ac+ad+all)-(ab+all)+(ac+all)-(ad+all)=2*ac := by ring

-- Coordinates encoded as x+5*y+25*z, with the center at (2,2,2).
def witnessSites : Finset Nat := {67,62,57,63,88,87,86,61}
def incident (s : Nat) : Finset Nat :=
  ({s+1,s-1,s+5,s-5,s+25,s-25} : Finset Nat).image
    (fun v => 125*(min s v)+max s v)
theorem incident_count : (witnessSites.biUnion incident).card = 39 := by native_decide

theorem witness_bound {k z zout mass : ℝ} (hz : 0 < z)
    (hcut : z ≤ Real.exp (39*k)*zout)
    (hw : k^6*zout^2 ≤ mass) :
    2*k^6*Real.exp (-(78*k)) ≤ 2*mass/z^2 := by
  have hsq : z^2 ≤ (Real.exp (39*k)*zout)^2 :=
    pow_le_pow_left hz.le hcut 2
  have hprod := mul_le_mul_of_nonneg_left hsq
    (show 0 ≤ 2*k^6*Real.exp (-(78*k)) by positivity)
  have hc : Real.exp (-(78*k)) * (Real.exp (39*k))^2 = 1 := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    convert Real.exp_zero using 2
    ring
  apply (le_div_iff (sq_pos_of_pos hz)).2
  calc
    _ ≤ _ := hprod
    _ = 2*k^6*zout^2 := by linear_combination 2*k^6*zout^2*hc
    _ ≤ _ := by linarith

end Cut75
