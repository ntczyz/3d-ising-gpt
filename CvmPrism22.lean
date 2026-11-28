import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

namespace CvmPrism22
noncomputable section

abbrev Q := Bool × Bool
abbrev Mat := Q → Q → ℝ
structure Sector where
  e : Bool → Bool → ℝ
  o : Bool → ℝ

def decode (z : Sector) (i j : Q) : ℝ :=
  (z.e i.1 j.1 + (if i.1 = j.1 then
    (if i.2 = j.2 then z.o i.1 else -z.o i.1) else 0))/2
def mul (a b : Mat) (i j : Q) : ℝ :=
  a i (false,false)*b (false,false) j + a i (false,true)*b (false,true) j +
  a i (true,false)*b (true,false) j + a i (true,true)*b (true,true) j
def smul (a b : Sector) : Sector :=
  ⟨fun i j => a.e i false * b.e false j + a.e i true * b.e true j,
   fun i => a.o i*b.o i⟩
def trace (a : Mat) := a (false,false) (false,false)+a (false,true) (false,true)+
  a (true,false) (true,false)+a (true,true) (true,true)

theorem compose (a b : Sector) : mul (decode a) (decode b) = decode (smul a b) := by
  funext ⟨i,s⟩ ⟨j,t⟩
  cases i <;> cases j <;> cases s <;> cases t <;> simp [mul,decode,smul] <;> ring

def identitySector : Sector := ⟨fun i j => if i=j then 1 else 0, fun _ => 1⟩
def physical : List Sector → Mat
  | [] => decode identitySector
  | x::xs => mul (decode x) (physical xs)
def sectors : List Sector → Sector
  | [] => identitySector
  | x::xs => smul x (sectors xs)
theorem all_lengths (w : List Sector) : physical w = decode (sectors w) := by
  induction w with
  | nil => rfl
  | cons h w ih => simp only [physical,sectors,ih,compose]

theorem closed_prism (w : List Sector) : trace (physical w) =
    (sectors w).e false false + (sectors w).e true true +
    (w.map fun x => x.o false).prod + (w.map fun x => x.o true).prod := by
  have odd : ∀ (q : List Sector) (i : Bool), (sectors q).o i = (q.map fun x => x.o i).prod := by
    intro q
    induction q with
    | nil => simp [sectors,identitySector]
    | cons h q ih => intro i; simp [sectors,smul,ih]
  rw [all_lengths]
  simp [trace,decode,← odd]
  ring

-- h,l are equal/unequal longitudinal weights when the rung parities agree.
-- Different rung parities cancel the two longitudinal couplings.
def localSector (h l : ℝ) (r : Bool → ℝ) : Sector :=
  ⟨fun i j => r j * (if i=j then h+l else 2), fun i => r i*(h-l)⟩
def boltzmann (h l : ℝ) (r : Bool → ℝ) (i j : Q) :=
  r j.1 * (if i.1 = j.1 then (if i.2=j.2 then h else l) else 1)
theorem ising_slice (h l : ℝ) (r : Bool → ℝ) :
    decode (localSector h l r) = boltzmann h l r := by
  funext ⟨i,s⟩ ⟨j,t⟩
  cases i <;> cases j <;> cases s <;> cases t <;> simp [decode,localSector,boltzmann] <;> ring

end
end CvmPrism22
