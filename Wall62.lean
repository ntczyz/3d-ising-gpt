import Wall61

namespace Wall62
open Wall61

-- In the inserted interval the exceptional site is minus instead of plus.
def mismatch (s t : Bool) : Int := if s = t then 0 else 1
theorem insert_edge (active neighbor base : Bool) (sep : active = true → base = false) :
    mismatch (base || active) neighbor - mismatch base neighbor =
      (if active then (if neighbor then -1 else 1) else 0) := by
  cases active <;> cases neighbor <;> cases base <;> simp_all [mismatch]

-- Split [a,b) at the ordinary neighbor's flip time h.
theorem interval_cost (a b h : ℤ) (hab : a ≤ b) :
    max 0 (min h b - a) - max 0 (b - max a h) =
      b-a-2*max 0 (b-max a h) := by omega

-- Interaction between any two decorations of neighboring height columns.
def bit (b : Bool) : ℤ := if b then 1 else 0
theorem two_columns (u v x y : Bool)
    (hx : x = true → u = false) (hy : y = true → v = false) :
    mismatch (u || x) (v || y) =
      mismatch u v + bit x * (1-2*bit v) + bit y * (1-2*bit u)
      - 2*bit x*bit y := by
  cases u <;> cases v <;> cases x <;> cases y <;> simp_all [mismatch,bit]

def group (e : Nat) := ns.filter (fun s => walls s == e)
def nested (a b : Nat) := a &&& b == a
def pairCount (j k : Nat) := ((group j).map
  (fun a => ((group k).filter (nested a)).length)).sum
def triple := (twos.map (fun b => (twos.filter (fun a => nested a b)).length *
  (twos.filter (nested b)).length)).sum
def size (s : Nat) := ((List.range 6).filter (fun i => s.testBit i)).length
def mono := (group 6).length + pairCount 2 4 + pairCount 3 3 + pairCount 4 2 + triple
def subtr := (ns.filter (fun s => 2*size s + walls s == 6)).length +
  2*corners + 2*corners*twos.length
theorem six_counts : mono = 252 ∧ subtr = 106 := by native_decide
def contact (a b : Nat) := bonds.any (fun edge =>
  a &&& (63 ^^^ b) == 2^edge.1 + 2^edge.2)
theorem contacts_eight :
   (twos.map (fun a => (twos.filter (contact a)).length)).sum = 16 := by native_decide
theorem true_split :
    (branchJetAt 12 1).get! 12 - (branchJetAt 12 (-1)).get! 12 =
      2*((mono : ℤ)+52-subtr) := by native_decide

end Wall62
