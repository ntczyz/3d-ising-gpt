import TraceDigits136

namespace Saturate208
open TraceDigits136
namespace Center

theorem two_bits (n : ℕ) (hn : 0 < n) :
    n.centralBinom^2 % 32 =
      if ones n = 1 then 4 else if ones n = 2 then 16 else 0 := by
  have eq := central_val n
  have pos := (Nat.centralBinom_pos n).ne'
  have low := ones_pos n hn
  have dv (a : ℕ) : 2^a ∣ n.centralBinom ↔ a ≤ ones n := by
    rw [padicValNat_dvd_iff_le pos,eq]
  by_cases e : ones n = 1
  · rw [if_pos e]
    have hd : 2 ∣ n.centralBinom := (dv 1).2 (by omega)
    have hn4 : ¬4 ∣ n.centralBinom := fun h => by
      have := (dv 2).1 h
      omega
    have h : n.centralBinom % 8 = 2 ∨ n.centralBinom % 8 = 6 := by omega
    rcases h with h|h
    · let a := n.centralBinom / 8
      have he : n.centralBinom = 2 + 8*a := by dsimp [a]; omega
      rw [he,show (2+8*a)^2 = 4+32*(a+2*a^2) by ring]
      omega
    · let a := n.centralBinom / 8
      have he : n.centralBinom = 6 + 8*a := by dsimp [a]; omega
      rw [he,show (6+8*a)^2 = 4+32*(1+3*a+2*a^2) by ring]
      omega
  rw [if_neg e]
  by_cases f : ones n = 2
  · rw [if_pos f]
    have hd : 4 ∣ n.centralBinom := (dv 2).2 (by omega)
    have hn8 : ¬8 ∣ n.centralBinom := fun h => by
      have := (dv 3).1 h
      omega
    let a := n.centralBinom / 8
    have he : n.centralBinom = 4 + 8*a := by dsimp [a]; omega
    rw [he,show (4+8*a)^2 = 16+32*(2*a+2*a^2) by ring]
    omega
  rw [if_neg f]
  obtain ⟨k,hk⟩ := (dv 3).2 (by omega)
  rw [hk,show (2^3*k)^2 = 32*(2*k^2) by ring]
  omega

theorem first_bit (n : ℕ) (hn : 0 < n) :
    n.centralBinom^2 % 16 = 4 ↔ ∃ j : ℕ, n = 2^j := by
  rw [← ones_one]
  have h := two_bits n hn
  split_ifs at h <;> omega

theorem other (n : ℕ) (hn : 0 < n) (h : ¬∃ j : ℕ, n = 2^j) :
    n.centralBinom^2 % 16 = 0 := by
  rw [← ones_one] at h
  have hm := two_bits n hn
  split_ifs at hm <;> omega

#print axioms two_bits
#print axioms first_bit
#print axioms other
end Center
end Saturate208
