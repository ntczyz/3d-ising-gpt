import DeepCap80
namespace Shell81

-- Degree-two odd port is exactly a hard equality at nonzero coupling.
theorem odd_port (a b t : ℝ) :
    ((1+t*a)*(1+t*b)-(1-t*a)*(1-t*b))/2 = t*(a+b) := by ring
theorem mixed_triple (t : ℝ) :
    ((1+t)^2*(1-t)-(1-t)^2*(1+t))/2=t*(1-t^2) := by ring

-- Ring edge flips are determined recursively by previous flip and the vertex charge.
def flips (prev : Bool) : List Bool → List Bool
  | [] => []
  | c::cs => let b := xor prev c; b :: flips b cs
def charges (prev : Bool) : List Bool → List Bool
  | [] => []
  | b::bs => xor prev b :: charges b bs
theorem decode (a : Bool) (cs : List Bool) : charges a (flips a cs) = cs := by
  induction cs generalizing a with
  | nil => rfl
  | cons c cs ih => cases a <;> cases c <;> simp [charges,flips,ih]
theorem encode (a : Bool) (bs : List Bool) : flips a (charges a bs) = bs := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => cases a <;> cases b <;> simp [charges,flips,ih]
theorem complement_flips (a : Bool) (cs : List Bool) :
    flips (!a) cs = (flips a cs).map (!·) := by
  induction cs generalizing a with
  | nil => rfl
  | cons c cs ih => cases a <;> cases c <;> simp only [flips,List.map] <;>
      congr 1 <;> first | exact ih true | exact ih false

def parents (h : Nat) := (DeepCap80.level (h+1)).map (DeepCap80.mask (DeepCap80.level h))
def pc (n : Nat) := ((List.range 16).filter n.testBit).length
def choices (p : Nat) (b : Bool) :=
  ((List.range (p+1)).filter (fun s => Nat.land s p == s && (pc s%2==1)==b)).map
    (fun s => (s,pc s))
def terms (h B : Nat) := (parents h).enum.foldl (fun acc (j,p) =>
  Cap80.join acc (choices p (B.testBit j))) [(0,0)]
theorem flags :
    let side := ((parents 2).enum.filter (fun x => pc x.2 == 2)).map (fun x => 2^x.1) |>.sum
    ((List.range 1024).filter (fun b => pc b%2==0 && 5 ≤ pc (Nat.land b side))).length=56 := by
  native_decide
theorem full_column :
    let c := terms 2 1023
    ((List.range 64).filter (fun s => pc s%2==0)).all (fun s =>
      Cap80.hist c s == Cap80.sparse [(10,6),(12,2)]) = true := by native_decide

-- Count minimum-size graphs with all ten lower tips sourced and an empty outer source.
def matchings : Array Nat := Id.run do
  let mut a := Array.mkArray 1024 0
  a := a.set! 0 1
  for p in parents 3 do
    let mut nxt := a
    for (pair,k) in choices p false do
      if k==2 then
        for s in [:1024] do
          if Nat.land s pair==0 then
            let j := Nat.xor s pair
            nxt := nxt.set! j (nxt[j]!+a[s]!)
    a := nxt
  return a
theorem full_tail : matchings[1023]! = 6 := by native_decide

def regeneratedLead := Id.run do
  let side := ((parents 2).enum.filter (fun x => pc x.2 == 2)).map (fun x => 2^x.1) |>.sum
  let m := matchings
  let mut total := 0
  for b in [:1024] do
    if pc b==6 && 5 ≤ pc (Nat.land b side) then
      let hist := Cap80.hist (terms 2 b) 0
      total := total+hist[6]!*m[b]!
  return total
theorem regenerated_lead : regeneratedLead = 76 := by native_decide

theorem aligned_response (t : ℝ) :
    ((3*t+t^3)^2*(1+3*t^2))*(1+3*t^2)^2 =
    (3*t+t^3)^2*(1+3*t^2)^3 := by ring
theorem deletion (N D z e : ℝ) : N*(D-z)-(N-e*z)*D=z*(e*D-N) := by ring

-- Process a matched parent and child while the other parents are retained as controls.
theorem recover_gate (t x y a b : ℝ) (ht : t ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    let p := a*((1+t)*x+(1-t)*y)
    let m := b*((1-t)*x+(1+t)*y)
    ((1+t)*(p/a)-(1-t)*(m/b))/(4*t) = x ∧
    ((1+t)*(m/b)-(1-t)*(p/a))/(4*t) = y := by
  dsimp
  constructor <;> field_simp <;> ring
theorem gate_det (t : ℝ) : (1+t)^2-(1-t)^2=4*t := by ring

def stage {S : Type*} (flip : S → S) (a : S → ℝ) (t : ℝ) (f : S → ℝ) (s : S) :=
  a s * ((1+t)*f s+(1-t)*f (flip s))
theorem stage_injective {S : Type*} (flip : S → S) (hf : Function.Involutive flip)
    (a : S → ℝ) (ha : ∀ s, a s ≠ 0) (t : ℝ) (ht : t ≠ 0) :
    Function.Injective (stage flip a t) := by
  intro f g e
  funext s
  let recover := fun (y : S → ℝ) => ((1+t)*(y s/a s)-(1-t)*(y (flip s)/a (flip s)))/(4*t)
  have inv (v : S → ℝ) : recover (stage flip a t v)=v s := by
    dsimp [recover,stage]
    rw [hf s]
    convert (recover_gate t (v s) (v (flip s)) (a s) (a (flip s)) ht (ha s) (ha _)).1 using 1
    ring
  exact (inv f).symm.trans ((congrArg recover e).trans (inv g))

theorem stages_injective {S : Type*} (l : List (S → S))
    (h : ∀ f ∈ l, Function.Injective f) :
    Function.Injective (l.foldr Function.comp id) := by
  induction l with
  | nil => exact fun _ _ e => e
  | cons f fs ih =>
    exact (h f (by simp)).comp (ih (fun g hg => h g (by simp [hg])))
end Shell81
