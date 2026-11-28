import OrbitFour98

namespace DOrbit98

-- r^i s^j is encoded by i+4j.  s r s = r^-1.
abbrev elements := List.range 8
def mul (a b : Nat) :=
  ((a%4 + (if a<4 then b%4 else 4-b%4))%4) +
  4*((a/4+b/4)%2)
def groupLaws : Bool :=
  elements.all fun a =>
    mul 0 a == a && mul a 0 == a &&
    (elements.any fun b => mul a b == 0 && mul b a == 0) &&
    (elements.all fun b => mul a b < 8 &&
      elements.all fun c => mul (mul a b) c == mul a (mul b c))

def subgroup (h : Nat) : Bool :=
  h.testBit 0 && elements.all fun a => !(h.testBit a) ||
    elements.all fun b => !(h.testBit b) || h.testBit (mul a b)
def allowed := (List.range 256).filter fun h => subgroup h && !(h.testBit 2)

-- A coset is encoded as a subset of the eight elements, with the identity
-- coset obtained by translating the subgroup by element 0.
def translate (a h : Nat) :=
  (elements.filter (fun b => h.testBit b)).foldl (fun z b => z ||| 2^(mul a b)) 0
def cosets (h : Nat) := (elements.map fun a => translate a h).eraseDups
def fixed (a h : Nat) :=
  ((cosets h).filter fun c => translate a c == c).length
def counts (h : Nat) :=
  ((cosets h).length, fixed 4 h, fixed 5 h, fixed 2 h)
def defect (h : Nat) : Int :=
  Int.ofNat (cosets h).length - 2*(Int.ofNat (fixed 4 h)+Int.ofNat (fixed 5 h))

theorem dihedral_table : groupLaws = true ∧ mul 1 1 = 2 ∧ mul 2 2 = 0 ∧
    mul 4 4 = 0 ∧ mul 1 4 = 5 ∧ mul (mul 4 1) 4 = 3 := by decide

theorem stabilizers : allowed = [1,17,33,65,129] := by native_decide
theorem coset_counts : allowed.map counts =
    [(8,0,0,0),(4,2,0,0),(4,0,2,0),(4,2,0,0),(4,0,2,0)] := by native_decide

theorem orbit_mod_eight (h : Nat) (hh : h<256) (hs : subgroup h = true)
    (hc : h.testBit 2 = false) : (8:ℤ) ∣ defect h := by
  have mem : h ∈ allowed := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr hh, ?_⟩
    change (subgroup h && !(h.testBit 2)) = true
    rw [hs,hc]
    rfl
  rw [stabilizers] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with e|e|e|e|e <;> subst h <;> decide
end DOrbit98
