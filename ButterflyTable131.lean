import ButterflyRaw131

namespace ButterflyTable131
open Butterfly131

theorem array_read (xs : Array Nat) (f : Nat → Int) (i : Nat) (h : i<xs.size) :
    (xs.map f)[i]! = f xs[i]! := by
  have hb : i<(xs.map f).size := by simpa using h
  exact (getElem!_pos (xs.map f) i hb).trans ((Array.getElem_map f xs i hb).trans
    (congrArg f (getElem!_pos xs i h).symm))

theorem array_value (f : Nat → Int) (i : Nat) (hi : i<49) :
    ((Array.range 49).map f)[i]! = f i := by
  have hbnd : i<(Array.range 49).size := by simpa using hi
  have indices : ∀ j : Fin 49,(Array.range 49)[j.val]! = j.val := by native_decide
  exact (array_read _ _ _ hbnd).trans (congrArg f (indices ⟨i,hi⟩))

theorem replace_counts (k : Nat) (hk : k≤48) (d z : Array Int) (c : Nat → Int)
    (votes : ∀ i, i<49 → z[i]! = c i)
    (rec : d[k]! = 2*(k:Int)*z[k]! - ((List.range k).map fun i => z[k-i]!*d[i]!).sum) :
    d[k]! = 2*(k:Int)*c k - ((List.range k).map fun i => c (k-i)*d[i]!).sum := by
  have same : ((List.range k).map fun i => z[k-i]!*d[i]!)=
      ((List.range k).map fun i => c (k-i)*d[i]!) :=
    List.map_congr (fun i _ => congrArg (fun x => x*d[i]!) (votes (k-i) (by omega)))
  simpa only [same,votes k (by omega)] using rec

theorem digit_value (h b c i : Nat) :
    digit (base (h+1) b c) (partition (base (h+1) b c) h b c) i =
      ButterflyDigits131.count i (ButterflyDigits131.energies h b c) := by
  unfold digit base
  exact ButterflyDigits131.digit_counts h b c i

theorem unpack (B w i target : Nat) (hi : i<49) (v : digit B w i=target) :
    ((Array.range 49).map (fun j => (digit B w j:Int)))[i]! = (target:Int) := by
  calc
    _ = (digit B w i:Int) := array_value (fun j => (digit B w j:Int)) i hi
    _ = (target:Int) := congrArg (fun n : Nat => (n:Int)) v

def checked (d z : Array Int) := (List.range 49).all fun k =>
  d[k]! == 2*(k:Int)*z[k]! - ((List.range k).map fun i => z[k-i]!*d[i]!).sum
theorem read_checked (d z : Array Int) (h : checked d z=true) (k : Nat) (hk : k≤48) :
    d[k]! = 2*(k:Int)*z[k]! - ((List.range k).map fun i => z[k-i]!*d[i]!).sum :=
  (beq_iff_eq _ _).mp (List.all_eq_true.mp h k (List.mem_range.mpr (by omega)))

def histogramArray (h b c : Nat) :=
  let B := base (h+1) b c
  (Array.range 49).map (fun j => (digit B (partition B h b c) j:Int))

attribute [local irreducible] getElem! Array.map partition BrickLT130.box
  ButterflyDigits131.energies ButterflyDigits131.count digit base

theorem hist_lookup (h b c i : Nat) (hi : i<49) :
    (histogramArray h b c)[i]! = (ButterflyDigits131.count i (ButterflyDigits131.energies h b c):Int) :=
  unpack (base (h+1) b c) (partition (base (h+1) b c) h b c) i
    (ButterflyDigits131.count i (ButterflyDigits131.energies h b c)) hi (digit_value h b c i)

theorem physical_rec (a b c k : Nat) (hc : 0<c) (hcb : c≤b) (hba : b≤a)
    (lo : 8≤a+b+c) (hi : a+b+c≤13) (hk : k≤48) :
    let d := BrickLT130.box 48 a b c
    let e := ButterflyDigits131.energies (a-1) b c
    d[k]! = 2*(k:Int)*(ButterflyDigits131.count k e:Int) -
      ((List.range k).map fun i => (ButterflyDigits131.count (k-i) e:Int)*d[i]!).sum := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a≠0 by omega)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b≠0 by omega)
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show c≠0 by omega)
  have valid := all_valid ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩
    (Nat.le_of_succ_le_succ hcb) (Nat.le_of_succ_le_succ hba) lo hi
  change boxValid (a+1) (b+1) (c+1)=true at valid
  let z := histogramArray a (b+1) (c+1)
  let d := BrickLT130.box 48 (a+1) (b+1) (c+1)
  have atK := read_checked d z valid k hk
  exact replace_counts k hk d z
    (fun i => (ButterflyDigits131.count i (ButterflyDigits131.energies a (b+1) (c+1)):Int))
    (hist_lookup a (b+1) (c+1)) atK

end ButterflyTable131
