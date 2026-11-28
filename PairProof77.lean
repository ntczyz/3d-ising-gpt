import Physical77
namespace PairProof77
open Certificate77 Spectrum77 Physical77

theorem factor_degrees :
    degrees fs1013 = [4,39,39,494] ∧ degrees fs1021 = [7,7,8,8,18,528] := by native_decide
theorem squarefree_data : ((fs1013.map Factor.f).toList).Nodup := by native_decide

def affineOrder (p d : Nat) :=
  p^d * ((List.range d).map (fun i => p^d-p^i)).prod
theorem affine_orders :
    (List.range 7).all (fun d => affineOrder 2 d % 13 != 0) = true ∧
    (List.range 3).all (fun d => affineOrder 3 d % 13 != 0) = true := by native_decide
theorem degree_split : 576 = 2^6*3^2 ∧ 39%13=0 ∧ Nat.Prime 13 := by native_decide

def checker := ((List.range 12).filter (fun i => (i/4+i%4)%2==1)).map (fun i => 2^i) |>.sum
theorem checker_cuts : (List.range 4096).all (fun s =>
    cuts s + cuts (Nat.xor checker s) == 17) = true := by native_decide
theorem checker_reflections : [false,true].all (fun h => [false,true].all (fun v =>
    let a := reflectMask checker h v
    a==checker || a==4095-checker)) = true := by native_decide

def reciprocal (p : Nat) (fs : Array Factor) : Bool := Id.run do
  let t := 5*23^(p-2)%p
  let alpha := t^12*(1+p-(t*t)%p)^17 % p
  let f := fs.foldl (fun a h => conv p (a.size+h.f.size-1) a h.f) #[1]
  -- x^n P(alpha/x)=P(0)P(x) coefficient by coefficient.
  return (Array.range 577).all (fun i => f[576-i]!*alpha^(576-i)%p == f[0]!*f[i]!%p)
theorem pair1013 : reciprocal 1013 fs1013 = true := by native_decide
theorem pair1021 : reciprocal 1021 fs1021 = true := by native_decide

-- All specializations in this rational congruence class reuse both certificates.
def stride : ℤ := 1013*1021
theorem residues (m n : ℤ) :
    (5+stride*m)%1013=5 ∧ (23+stride*n)%1013=23 ∧
    (5+stride*m)%1021=5 ∧ (23+stride*n)%1021=23 := by
  unfold stride
  omega

theorem dense_mesh (y ε : ℝ) (hε : 0 < ε) :
    ∃ (m : ℤ) (n : ℕ),
      let q := (5+1034273*(m:ℝ))/(23+1034273*(n:ℝ))
      q ≤ y ∧ y < q+ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  have hn' : 1 < (n:ℝ)*ε := (div_lt_iff hε).1 hn
  let D : ℝ := 23+1034273*(n:ℝ)
  have hD : 0 < D := by dsimp [D]; positivity
  let x := (y*D-5)/1034273
  refine ⟨⌊x⌋,n,?_⟩
  change (5+1034273*(⌊x⌋:ℝ))/D ≤ y ∧ y < (5+1034273*(⌊x⌋:ℝ))/D+ε
  have lo := Int.floor_le x
  have hi := Int.lt_floor_add_one x
  have hx : 1034273*x = y*D-5 := by dsimp [x]; ring
  constructor
  · apply (div_le_iff hD).2
    linarith only [lo,hx]
  · have step : 1034273 < ε*D := by dsimp [D]; nlinarith
    have h : y-ε < (5+1034273*(⌊x⌋:ℝ))/D := by
      apply (lt_div_iff hD).2
      rw [sub_mul]
      linarith only [hi,hx,step]
    linarith
end PairProof77
