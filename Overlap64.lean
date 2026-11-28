import Envelope63

namespace Overlap64
def edges : List (Nat × Nat) := (List.range 6).bind (fun i =>
  (List.range 4).map (fun j => (i, (if i < 3 then 6 else 8) + j)))
def diag (a b : Nat) := ((List.range 4096).map (fun s =>
  let k := (edges.filter (fun e => s.testBit e.1 != s.testBit e.2)).length
  a^k * b^(24-k))).toArray
def advance (a b : Nat) (d v : Array Nat) : Array Nat := Id.run do
  let mut w := ((List.range 4096).map (fun s => v.get! s * d.get! s)).toArray
  for i in List.range 12 do
    let old := w
    w := ((List.range 4096).map (fun s =>
      b*old.get! s + a*old.get! (s ^^^ (2^i)))).toArray
  return w
def enclosure (a b lo hi den : Nat) := Id.run do
  let d := diag a b
  let mut v := Array.mkArray 4096 1
  for _ in List.range 24 do
    let w := advance a b d v
    let top := w.foldl max 1
    v := w.map (fun x => 1+10^15*x/top)
  let w := advance a b d v
  return (List.range 4096).all (fun s =>
    let scale := b^36*v.get! s
    lo*scale < den*w.get! s && den*w.get! s < hi*scale)
theorem pair_root : enclosure 9 14 4646312 4646314 1000000 = true := by native_decide
theorem comparison :
    (4646314 : ℚ)^2/1000000^2 < 28249830163^3/10000000000^3 := by norm_num

def code (a b : Nat) := (a+12)%12*12+(b+12)%12
-- two neighboring plaquette centers in checkerboard coordinates on a 12-torus
def face (a b : Nat) := [code a b,code (a+1) b,code a (b+1),code (a+1) (b+1)]
theorem pair_cover :
    let parts := (List.range 12).bind (fun a => (List.range 12).map
      (fun b => (face a b ++ face (a+1) b).eraseDups))
    parts.all (fun s => s.length == 6) = true ∧
    (List.range 144).all (fun i => (parts.filter (fun s => s.contains i)).length == 6) = true := by
  native_decide

-- Zero-extended plaquette multiplicities. Each vertex sees four faces.
theorem four_divides_faces (r : ℕ → ℕ → ℤ)
    (row : ∀ j, r 0 j = 0) (col : ∀ i, r i 0 = 0)
    (localDeg : ∀ i j, (4 : ℤ) ∣
      r i j + r (i+1) j + r i (j+1) + r (i+1) (j+1)) :
    ∀ i j, (4 : ℤ) ∣ r i j := by
  intro i
  induction i with
  | zero => intro j; simp [row]
  | succ i ih =>
    intro j
    induction j with
    | zero => simp [col]
    | succ j prev =>
      obtain ⟨a,ha⟩ := ih j
      obtain ⟨b,hb⟩ := prev
      obtain ⟨c,hc⟩ := ih (j+1)
      obtain ⟨d,hd⟩ := localDeg i j
      exact ⟨d-a-b-c, by omega⟩

theorem only_four_or_zero (v : ℤ) (h : 4 ∣ v) (lo : 0 ≤ v) (hi : v ≤ 4) :
    v = 0 ∨ v = 4 := by omega

theorem low_degree_excursion (q L : ℝ) (d : ℕ)
    (eig : L^2-(1+q^d)*L+q^d*(1-q^2)=0) :
    (L-1)*(L-q^d)=q^(d+2) := by rw [pow_add]; linarith only [eig]

theorem comparison_cut :
    (List.range 5).all (fun i => (List.range 5).all (fun j =>
      i+j == 0 || i+j == 8 || 4 ≤ i*(4-j)+j*(4-i))) = true := by native_decide
end Overlap64
