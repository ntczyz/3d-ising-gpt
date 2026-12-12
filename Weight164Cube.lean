import Fold163Tree
open Finset Classical
open scoped BigOperators
noncomputable section
namespace Weight164

/- The first two horizontal pairs in each face have selected counts in Fin 3.
   The four vertical edges have selected count in Fin 5. -/
abbrev Face := Fin 3 × Fin 3
abbrev Block := Face × Face × Fin 5

def picked (n : ℕ) (a : Fin (n+1)) (flip : Bool) :=
  if flip then n - a.val else a.val

def faceCount (p : Face) (a c : Bool) :=
  picked 2 p.1 (xor a c) + picked 2 p.2 a

def localSum (p : Block) (t : ℝ) :=
  ∑ c : Bool, ∑ a : Bool, ∑ b : Bool,
    t ^ (picked 4 p.2.2 c + faceCount p.1 a c + faceCount p.2.1 b c)

def kindTable : Fin 3 → Fin 3 → Fin 4 :=
  ![![0,2,1],![2,3,2],![1,2,0]]
def kind (p : Face) := kindTable p.1 p.2

def shape (t : ℝ) : Fin 4 → ℝ × ℝ :=
  ![(1+t^4,2*t^2),(2*t^2,1+t^4),(t+t^3,t+t^3),(2*t^2,2*t^2)]

theorem face_formula (p : Face) (t : ℝ) :
    (t^faceCount p false false + t^faceCount p true false,
     t^faceCount p false true + t^faceCount p true true) = shape t (kind p) := by
  obtain ⟨i,j⟩ := p
  fin_cases i <;> fin_cases j <;>
    norm_num [faceCount,picked,kind,kindTable,shape,Fin.isValue] <;>
    first | constructor <;> ring | ring

def grouped (i j : Fin 4) (k : Fin 5) (t : ℝ) :=
  t^k.val * (shape t i).1 * (shape t j).1 +
  t^(4-k.val) * (shape t i).2 * (shape t j).2

theorem local_grouped (p : Block) (t : ℝ) :
    localSum p t = grouped (kind p.1) (kind p.2.1) p.2.2 t := by
  rw [grouped,←face_formula,←face_formula]
  simp only [localSum,Fintype.sum_bool,picked,if_true,Bool.false_eq_true,if_false,pow_add]
  ring

def index : Fin 4 → Fin 4 → Fin 5 → Fin 21 :=
  ![![![0,2,7,11,13],![3,9,15,9,3],![1,6,12,16,8],![4,10,17,18,14]],
    ![![3,9,15,9,3],![13,11,7,2,0],![8,16,12,6,1],![14,18,17,10,4]],
    ![![1,6,12,16,8],![8,16,12,6,1],![5,12,17,12,5],![9,17,19,17,9]],
    ![![4,10,17,18,14],![14,18,17,10,4],![9,17,19,17,9],![15,19,20,19,15]]]

def label (p : Block) := index (kind p.1) (kind p.2.1) p.2.2

/- Index 11 denotes the constant 1. -/
def atom (t : ℝ) : Fin 12 → ℝ :=
  ![(2*t^4-t^2+1)/2,(3*t^4+1)/4,(5*t^8+2*t^4+1)/8,(t^2+1)/2,
    (t^4+1)/2,(t^4+3)/4,(t^4-t^2+2)/2,(t^6+3*t^4-t^2+1)/4,
    (t^6-t^4+3*t^2+1)/4,(t^8+2*t^4+5)/8,(t^8+6*t^4+1)/8,1]

abbrev Code := Fin 7 × Fin 12 × Fin 12 × Fin 12
def code : Fin 21 → Code :=
  ![(0,2,11,11),(1,3,3,0),(1,3,7,11),(2,4,4,11),(2,3,0,11),
    (2,3,3,4),(2,3,1,11),(2,10,11,11),(3,3,3,6),(3,3,4,11),
    (3,1,11,11),(3,3,8,11),(3,3,3,3),(4,9,11,11),(4,3,6,11),
    (4,4,11,11),(4,3,5,11),(4,3,3,11),(5,5,11,11),(5,3,11,11),
    (6,11,11,11)]

def decode (v : Code) (t : ℝ) :=
  8 * t^v.1.val * atom t v.2.1 * atom t v.2.2.1 * atom t v.2.2.2

set_option maxHeartbeats 6000000 in
theorem table (i j : Fin 4) (k : Fin 5) (t : ℝ) :
    grouped i j k t = decode (code (index i j k)) t := by
  fin_cases i <;> fin_cases j <;> fin_cases k
  · change t^0 * (1+t^4) * (1+t^4) + t^4 * (2*t^2) * (2*t^2) =
      8 * t^0 * ((5*t^8+2*t^4+1)/8) * (1) * (1)
    ring
  · change t^1 * (1+t^4) * (1+t^4) + t^3 * (2*t^2) * (2*t^2) =
      8 * t^1 * ((t^2+1)/2) * ((t^6+3*t^4-t^2+1)/4) * (1)
    ring
  · change t^2 * (1+t^4) * (1+t^4) + t^2 * (2*t^2) * (2*t^2) =
      8 * t^2 * ((t^8+6*t^4+1)/8) * (1) * (1)
    ring
  · change t^3 * (1+t^4) * (1+t^4) + t^1 * (2*t^2) * (2*t^2) =
      8 * t^3 * ((t^2+1)/2) * ((t^6-t^4+3*t^2+1)/4) * (1)
    ring
  · change t^4 * (1+t^4) * (1+t^4) + t^0 * (2*t^2) * (2*t^2) =
      8 * t^4 * ((t^8+2*t^4+5)/8) * (1) * (1)
    ring
  · change t^0 * (1+t^4) * (2*t^2) + t^4 * (2*t^2) * (1+t^4) =
      8 * t^2 * ((t^4+1)/2) * ((t^4+1)/2) * (1)
    ring
  · change t^1 * (1+t^4) * (2*t^2) + t^3 * (2*t^2) * (1+t^4) =
      8 * t^3 * ((t^2+1)/2) * ((t^4+1)/2) * (1)
    ring
  · change t^2 * (1+t^4) * (2*t^2) + t^2 * (2*t^2) * (1+t^4) =
      8 * t^4 * ((t^4+1)/2) * (1) * (1)
    ring
  · change t^3 * (1+t^4) * (2*t^2) + t^1 * (2*t^2) * (1+t^4) =
      8 * t^3 * ((t^2+1)/2) * ((t^4+1)/2) * (1)
    ring
  · change t^4 * (1+t^4) * (2*t^2) + t^0 * (2*t^2) * (1+t^4) =
      8 * t^2 * ((t^4+1)/2) * ((t^4+1)/2) * (1)
    ring
  · change t^0 * (1+t^4) * (t+t^3) + t^4 * (2*t^2) * (t+t^3) =
      8 * t^1 * ((t^2+1)/2) * ((t^2+1)/2) * ((2*t^4-t^2+1)/2)
    ring
  · change t^1 * (1+t^4) * (t+t^3) + t^3 * (2*t^2) * (t+t^3) =
      8 * t^2 * ((t^2+1)/2) * ((3*t^4+1)/4) * (1)
    ring
  · change t^2 * (1+t^4) * (t+t^3) + t^2 * (2*t^2) * (t+t^3) =
      8 * t^3 * ((t^2+1)/2) * ((t^2+1)/2) * ((t^2+1)/2)
    ring
  · change t^3 * (1+t^4) * (t+t^3) + t^1 * (2*t^2) * (t+t^3) =
      8 * t^4 * ((t^2+1)/2) * ((t^4+3)/4) * (1)
    ring
  · change t^4 * (1+t^4) * (t+t^3) + t^0 * (2*t^2) * (t+t^3) =
      8 * t^3 * ((t^2+1)/2) * ((t^2+1)/2) * ((t^4-t^2+2)/2)
    ring
  · change t^0 * (1+t^4) * (2*t^2) + t^4 * (2*t^2) * (2*t^2) =
      8 * t^2 * ((t^2+1)/2) * ((2*t^4-t^2+1)/2) * (1)
    ring
  · change t^1 * (1+t^4) * (2*t^2) + t^3 * (2*t^2) * (2*t^2) =
      8 * t^3 * ((3*t^4+1)/4) * (1) * (1)
    ring
  · change t^2 * (1+t^4) * (2*t^2) + t^2 * (2*t^2) * (2*t^2) =
      8 * t^4 * ((t^2+1)/2) * ((t^2+1)/2) * (1)
    ring
  · change t^3 * (1+t^4) * (2*t^2) + t^1 * (2*t^2) * (2*t^2) =
      8 * t^5 * ((t^4+3)/4) * (1) * (1)
    ring
  · change t^4 * (1+t^4) * (2*t^2) + t^0 * (2*t^2) * (2*t^2) =
      8 * t^4 * ((t^2+1)/2) * ((t^4-t^2+2)/2) * (1)
    ring
  · change t^0 * (2*t^2) * (1+t^4) + t^4 * (1+t^4) * (2*t^2) =
      8 * t^2 * ((t^4+1)/2) * ((t^4+1)/2) * (1)
    ring
  · change t^1 * (2*t^2) * (1+t^4) + t^3 * (1+t^4) * (2*t^2) =
      8 * t^3 * ((t^2+1)/2) * ((t^4+1)/2) * (1)
    ring
  · change t^2 * (2*t^2) * (1+t^4) + t^2 * (1+t^4) * (2*t^2) =
      8 * t^4 * ((t^4+1)/2) * (1) * (1)
    ring
  · change t^3 * (2*t^2) * (1+t^4) + t^1 * (1+t^4) * (2*t^2) =
      8 * t^3 * ((t^2+1)/2) * ((t^4+1)/2) * (1)
    ring
  · change t^4 * (2*t^2) * (1+t^4) + t^0 * (1+t^4) * (2*t^2) =
      8 * t^2 * ((t^4+1)/2) * ((t^4+1)/2) * (1)
    ring
  · change t^0 * (2*t^2) * (2*t^2) + t^4 * (1+t^4) * (1+t^4) =
      8 * t^4 * ((t^8+2*t^4+5)/8) * (1) * (1)
    ring
  · change t^1 * (2*t^2) * (2*t^2) + t^3 * (1+t^4) * (1+t^4) =
      8 * t^3 * ((t^2+1)/2) * ((t^6-t^4+3*t^2+1)/4) * (1)
    ring
  · change t^2 * (2*t^2) * (2*t^2) + t^2 * (1+t^4) * (1+t^4) =
      8 * t^2 * ((t^8+6*t^4+1)/8) * (1) * (1)
    ring
  · change t^3 * (2*t^2) * (2*t^2) + t^1 * (1+t^4) * (1+t^4) =
      8 * t^1 * ((t^2+1)/2) * ((t^6+3*t^4-t^2+1)/4) * (1)
    ring
  · change t^4 * (2*t^2) * (2*t^2) + t^0 * (1+t^4) * (1+t^4) =
      8 * t^0 * ((5*t^8+2*t^4+1)/8) * (1) * (1)
    ring
  · change t^0 * (2*t^2) * (t+t^3) + t^4 * (1+t^4) * (t+t^3) =
      8 * t^3 * ((t^2+1)/2) * ((t^2+1)/2) * ((t^4-t^2+2)/2)
    ring
  · change t^1 * (2*t^2) * (t+t^3) + t^3 * (1+t^4) * (t+t^3) =
      8 * t^4 * ((t^2+1)/2) * ((t^4+3)/4) * (1)
    ring
  · change t^2 * (2*t^2) * (t+t^3) + t^2 * (1+t^4) * (t+t^3) =
      8 * t^3 * ((t^2+1)/2) * ((t^2+1)/2) * ((t^2+1)/2)
    ring
  · change t^3 * (2*t^2) * (t+t^3) + t^1 * (1+t^4) * (t+t^3) =
      8 * t^2 * ((t^2+1)/2) * ((3*t^4+1)/4) * (1)
    ring
  · change t^4 * (2*t^2) * (t+t^3) + t^0 * (1+t^4) * (t+t^3) =
      8 * t^1 * ((t^2+1)/2) * ((t^2+1)/2) * ((2*t^4-t^2+1)/2)
    ring
  · change t^0 * (2*t^2) * (2*t^2) + t^4 * (1+t^4) * (2*t^2) =
      8 * t^4 * ((t^2+1)/2) * ((t^4-t^2+2)/2) * (1)
    ring
  · change t^1 * (2*t^2) * (2*t^2) + t^3 * (1+t^4) * (2*t^2) =
      8 * t^5 * ((t^4+3)/4) * (1) * (1)
    ring
  · change t^2 * (2*t^2) * (2*t^2) + t^2 * (1+t^4) * (2*t^2) =
      8 * t^4 * ((t^2+1)/2) * ((t^2+1)/2) * (1)
    ring
  · change t^3 * (2*t^2) * (2*t^2) + t^1 * (1+t^4) * (2*t^2) =
      8 * t^3 * ((3*t^4+1)/4) * (1) * (1)
    ring
  · change t^4 * (2*t^2) * (2*t^2) + t^0 * (1+t^4) * (2*t^2) =
      8 * t^2 * ((t^2+1)/2) * ((2*t^4-t^2+1)/2) * (1)
    ring
  · change t^0 * (t+t^3) * (1+t^4) + t^4 * (t+t^3) * (2*t^2) =
      8 * t^1 * ((t^2+1)/2) * ((t^2+1)/2) * ((2*t^4-t^2+1)/2)
    ring
  · change t^1 * (t+t^3) * (1+t^4) + t^3 * (t+t^3) * (2*t^2) =
      8 * t^2 * ((t^2+1)/2) * ((3*t^4+1)/4) * (1)
    ring
  · change t^2 * (t+t^3) * (1+t^4) + t^2 * (t+t^3) * (2*t^2) =
      8 * t^3 * ((t^2+1)/2) * ((t^2+1)/2) * ((t^2+1)/2)
    ring
  · change t^3 * (t+t^3) * (1+t^4) + t^1 * (t+t^3) * (2*t^2) =
      8 * t^4 * ((t^2+1)/2) * ((t^4+3)/4) * (1)
    ring
  · change t^4 * (t+t^3) * (1+t^4) + t^0 * (t+t^3) * (2*t^2) =
      8 * t^3 * ((t^2+1)/2) * ((t^2+1)/2) * ((t^4-t^2+2)/2)
    ring
  · change t^0 * (t+t^3) * (2*t^2) + t^4 * (t+t^3) * (1+t^4) =
      8 * t^3 * ((t^2+1)/2) * ((t^2+1)/2) * ((t^4-t^2+2)/2)
    ring
  · change t^1 * (t+t^3) * (2*t^2) + t^3 * (t+t^3) * (1+t^4) =
      8 * t^4 * ((t^2+1)/2) * ((t^4+3)/4) * (1)
    ring
  · change t^2 * (t+t^3) * (2*t^2) + t^2 * (t+t^3) * (1+t^4) =
      8 * t^3 * ((t^2+1)/2) * ((t^2+1)/2) * ((t^2+1)/2)
    ring
  · change t^3 * (t+t^3) * (2*t^2) + t^1 * (t+t^3) * (1+t^4) =
      8 * t^2 * ((t^2+1)/2) * ((3*t^4+1)/4) * (1)
    ring
  · change t^4 * (t+t^3) * (2*t^2) + t^0 * (t+t^3) * (1+t^4) =
      8 * t^1 * ((t^2+1)/2) * ((t^2+1)/2) * ((2*t^4-t^2+1)/2)
    ring
  · change t^0 * (t+t^3) * (t+t^3) + t^4 * (t+t^3) * (t+t^3) =
      8 * t^2 * ((t^2+1)/2) * ((t^2+1)/2) * ((t^4+1)/2)
    ring
  · change t^1 * (t+t^3) * (t+t^3) + t^3 * (t+t^3) * (t+t^3) =
      8 * t^3 * ((t^2+1)/2) * ((t^2+1)/2) * ((t^2+1)/2)
    ring
  · change t^2 * (t+t^3) * (t+t^3) + t^2 * (t+t^3) * (t+t^3) =
      8 * t^4 * ((t^2+1)/2) * ((t^2+1)/2) * (1)
    ring
  · change t^3 * (t+t^3) * (t+t^3) + t^1 * (t+t^3) * (t+t^3) =
      8 * t^3 * ((t^2+1)/2) * ((t^2+1)/2) * ((t^2+1)/2)
    ring
  · change t^4 * (t+t^3) * (t+t^3) + t^0 * (t+t^3) * (t+t^3) =
      8 * t^2 * ((t^2+1)/2) * ((t^2+1)/2) * ((t^4+1)/2)
    ring
  · change t^0 * (t+t^3) * (2*t^2) + t^4 * (t+t^3) * (2*t^2) =
      8 * t^3 * ((t^2+1)/2) * ((t^4+1)/2) * (1)
    ring
  · change t^1 * (t+t^3) * (2*t^2) + t^3 * (t+t^3) * (2*t^2) =
      8 * t^4 * ((t^2+1)/2) * ((t^2+1)/2) * (1)
    ring
  · change t^2 * (t+t^3) * (2*t^2) + t^2 * (t+t^3) * (2*t^2) =
      8 * t^5 * ((t^2+1)/2) * (1) * (1)
    ring
  · change t^3 * (t+t^3) * (2*t^2) + t^1 * (t+t^3) * (2*t^2) =
      8 * t^4 * ((t^2+1)/2) * ((t^2+1)/2) * (1)
    ring
  · change t^4 * (t+t^3) * (2*t^2) + t^0 * (t+t^3) * (2*t^2) =
      8 * t^3 * ((t^2+1)/2) * ((t^4+1)/2) * (1)
    ring
  · change t^0 * (2*t^2) * (1+t^4) + t^4 * (2*t^2) * (2*t^2) =
      8 * t^2 * ((t^2+1)/2) * ((2*t^4-t^2+1)/2) * (1)
    ring
  · change t^1 * (2*t^2) * (1+t^4) + t^3 * (2*t^2) * (2*t^2) =
      8 * t^3 * ((3*t^4+1)/4) * (1) * (1)
    ring
  · change t^2 * (2*t^2) * (1+t^4) + t^2 * (2*t^2) * (2*t^2) =
      8 * t^4 * ((t^2+1)/2) * ((t^2+1)/2) * (1)
    ring
  · change t^3 * (2*t^2) * (1+t^4) + t^1 * (2*t^2) * (2*t^2) =
      8 * t^5 * ((t^4+3)/4) * (1) * (1)
    ring
  · change t^4 * (2*t^2) * (1+t^4) + t^0 * (2*t^2) * (2*t^2) =
      8 * t^4 * ((t^2+1)/2) * ((t^4-t^2+2)/2) * (1)
    ring
  · change t^0 * (2*t^2) * (2*t^2) + t^4 * (2*t^2) * (1+t^4) =
      8 * t^4 * ((t^2+1)/2) * ((t^4-t^2+2)/2) * (1)
    ring
  · change t^1 * (2*t^2) * (2*t^2) + t^3 * (2*t^2) * (1+t^4) =
      8 * t^5 * ((t^4+3)/4) * (1) * (1)
    ring
  · change t^2 * (2*t^2) * (2*t^2) + t^2 * (2*t^2) * (1+t^4) =
      8 * t^4 * ((t^2+1)/2) * ((t^2+1)/2) * (1)
    ring
  · change t^3 * (2*t^2) * (2*t^2) + t^1 * (2*t^2) * (1+t^4) =
      8 * t^3 * ((3*t^4+1)/4) * (1) * (1)
    ring
  · change t^4 * (2*t^2) * (2*t^2) + t^0 * (2*t^2) * (1+t^4) =
      8 * t^2 * ((t^2+1)/2) * ((2*t^4-t^2+1)/2) * (1)
    ring
  · change t^0 * (2*t^2) * (t+t^3) + t^4 * (2*t^2) * (t+t^3) =
      8 * t^3 * ((t^2+1)/2) * ((t^4+1)/2) * (1)
    ring
  · change t^1 * (2*t^2) * (t+t^3) + t^3 * (2*t^2) * (t+t^3) =
      8 * t^4 * ((t^2+1)/2) * ((t^2+1)/2) * (1)
    ring
  · change t^2 * (2*t^2) * (t+t^3) + t^2 * (2*t^2) * (t+t^3) =
      8 * t^5 * ((t^2+1)/2) * (1) * (1)
    ring
  · change t^3 * (2*t^2) * (t+t^3) + t^1 * (2*t^2) * (t+t^3) =
      8 * t^4 * ((t^2+1)/2) * ((t^2+1)/2) * (1)
    ring
  · change t^4 * (2*t^2) * (t+t^3) + t^0 * (2*t^2) * (t+t^3) =
      8 * t^3 * ((t^2+1)/2) * ((t^4+1)/2) * (1)
    ring
  · change t^0 * (2*t^2) * (2*t^2) + t^4 * (2*t^2) * (2*t^2) =
      8 * t^4 * ((t^4+1)/2) * (1) * (1)
    ring
  · change t^1 * (2*t^2) * (2*t^2) + t^3 * (2*t^2) * (2*t^2) =
      8 * t^5 * ((t^2+1)/2) * (1) * (1)
    ring
  · change t^2 * (2*t^2) * (2*t^2) + t^2 * (2*t^2) * (2*t^2) =
      8 * t^6 * (1) * (1) * (1)
    ring
  · change t^3 * (2*t^2) * (2*t^2) + t^1 * (2*t^2) * (2*t^2) =
      8 * t^5 * ((t^2+1)/2) * (1) * (1)
    ring
  · change t^4 * (2*t^2) * (2*t^2) + t^0 * (2*t^2) * (2*t^2) =
      8 * t^4 * ((t^4+1)/2) * (1) * (1)
    ring

theorem cube (p : Block) (t : ℝ) :
    localSum p t = decode (code (label p)) t := by
  rw [local_grouped,table,label]

#print axioms face_formula
#print axioms cube
end Weight164

