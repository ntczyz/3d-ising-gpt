import BrickTable131
import EndpointCost131
import ButterflyDigits131

namespace BrickTwenty131
open CubicSupport131 Linked131 PowerSeries BrickTable131

/-- Integer certificates indexed by volume and internal nearest-neighbour bond count.
These two indices distinguish the seven unordered brick dimensions under this cutoff. -/
def higher (n e : ℕ) : ℤ × ℤ × ℤ :=
  match n,e with
  | 1,_ => (0,12,0)
  | 2,_ => (-64,96,-20)
  | 3,_ => (-192,216,-200)
  | 4,3 => (-320,372,-500)
  | 4,_ => (-480,480,-960)
  | 6,_ => (-1024,1224,-3020)
  | 8,_ => (-2112,2976,-8400)
  | _,_ => (0,0,0)

def row20 (a b c k : ℕ) : ℤ :=
  let v := higher (a*b*c) (bondCount a b c)
  match k with
  | 16 => v.1
  | 18 => v.2.1
  | 20 => v.2.2
  | _ => row a b c k

def histogram (a b c k : ℕ) : ℤ :=
  let n := a*b*c
  let e := bondCount a b c
  let higherCounts : ℕ × ℕ × ℕ :=
    match n,e with
    | 4,4 => (1,0,0)
    | 4,3 => (2,1,0)
    | 6,_ => (10,10,9)
    | 8,_ => (30,40,54)
    | _,_ => (0,0,0)
  match k with
  | 0 => 1
  | 6 => n
  | 10 => e
  | 12 => (n*(n-1)/2-e:ℕ)
  | 14 => pathCount a b c
  | 16 => higherCounts.1
  | 18 => higherCounts.2.1
  | 20 => higherCounts.2.2
  | _ => 0

def HistTest (a b c : ℕ) := ∀ k : Fin 22, hist (box a b c) k.val=histogram a b c k.val
instance (a b c : ℕ) : Decidable (HistTest a b c) :=
  inferInstanceAs (Decidable (∀ k : Fin 22, hist (box a b c) k.val=histogram a b c k.val))

/-- Packing the finite histogram evaluates the exposed bonds of each spin
configuration once. Base 512 exceeds the 256 states of the largest brick. -/
private def spectrum (a b c : ℕ) :=
  (box a b c).powerset.val.map EndpointCost131.tally

private def packed (m : Multiset ℕ) : ℕ := (m.map (fun h => 512^h)).sum

private def expected (n e : ℕ) : ℕ :=
  match n,e with
  | 1,_ => 18014398509481985
  | 2,_ => 1237940039321409071918088193
  | 3,_ => 85070916251264154371195238759289323521
  | 4,3 => 5846051150984150891080866429431473226949423267841
  | 4,_ => 22301085481546586139076192314400798949769217
  | 6,_ => 1205217325712570788157735604926954554346486217791189576318977
  | 8,_ => 3685944670924654858387299842280769166212031636994482301002506567681
  | _,_ => 0

private theorem digit (m : Multiset ℕ) (small : Multiset.card m<512) (k : ℕ) :
    (packed m / 512^k)%512=m.count k := by
  induction m using Quotient.inductionOn with
  | h l =>
    change (packed (l:Multiset ℕ)/512^k)%512=(l:Multiset ℕ).count k
    have code (a : List ℕ) : packed (a:Multiset ℕ)=ButterflyDigits131.sumPower 512 a := by
      induction a with
      | nil => rfl
      | cons v t ih => simpa [packed,ButterflyDigits131.sumPower] using ih
    have count (a : List ℕ) : ButterflyDigits131.count k a=a.count k := by
      induction a with
      | nil => rfl
      | cons v t ih => simp [ButterflyDigits131.count,List.count_cons,ih,Nat.add_comm]
    rw [code,Multiset.coe_count,←count]
    exact ButterflyDigits131.no_carry 512 l small k

private theorem counts (a b c k : ℕ) : hist (box a b c) k=((spectrum a b c).count k:ℤ) := by
  simp only [spectrum,Multiset.count_map,←EndpointCost131.cardinal,hist,Finset.sum_boole]
  rfl

private def CodeTest (a b c : ℕ) :=
  packed (spectrum a b c)=expected (a*b*c) (bondCount a b c) ∧ (box a b c).card≤8
private instance (a b c : ℕ) : Decidable (CodeTest a b c) := inferInstanceAs (Decidable (_ ∧ _))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem codes : ∀ a b c : Fin 4, a.val+b.val+c.val≤3 →
    CodeTest (a.val+1) (b.val+1) (c.val+1) := by decide

private def DigitTest (a b c : ℕ) := ∀ k : Fin 22,
  (((expected (a*b*c) (bondCount a b c)/512^k.val)%512:ℕ):ℤ)=histogram a b c k.val
private instance (a b c : ℕ) : Decidable (DigitTest a b c) := inferInstanceAs (Decidable (∀ k : Fin 22,
  (((expected (a*b*c) (bondCount a b c)/512^k.val)%512:ℕ):ℤ)=histogram a b c k.val))

private theorem digits : ∀ a b c : Fin 4, a.val+b.val+c.val≤3 →
    DigitTest (a.val+1) (b.val+1) (c.val+1) := by decide

theorem table : ∀ a b c : Fin 4, a.val+b.val+c.val≤3 →
    HistTest (a.val+1) (b.val+1) (c.val+1) := by
  intro a b c size k
  obtain ⟨code,card⟩ := codes a b c size
  have small : Multiset.card (spectrum (a.val+1) (b.val+1) (c.val+1))<512 := by
    rw [spectrum,Multiset.card_map,←Finset.card_def,Finset.card_powerset]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) card) (by decide : 2^8<512)
  rw [counts,←digit _ small,code]
  exact digits a b c size k

def RowTest (a b c : ℕ) := ∀ k : Fin 22, row20 a b c k.val =
  2*k.val*histogram a b c k.val-∑ i : Fin k.val,histogram a b c (k.val-i.val)*row20 a b c i.val
instance (a b c : ℕ) : Decidable (RowTest a b c) :=
  inferInstanceAs (Decidable (∀ k : Fin 22, row20 a b c k.val=
    2*k.val*histogram a b c k.val-∑ i : Fin k.val,histogram a b c (k.val-i.val)*row20 a b c i.val))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem rows : ∀ a b c : Fin 4, a.val+b.val+c.val≤3 →
    RowTest (a.val+1) (b.val+1) (c.val+1) := by decide

theorem verified (a b c k : ℕ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (size : a+b+c≤6) (hk : k≤21) :
    coeff ℝ k (F per (box a b c))=(row20 a b c k:ℝ) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b≠0)
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c≠0)
  have valid := table ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ (by simp; omega)
  have certs := rows ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ (by simp; omega)
  apply certify _ _ 21 _ k hk
  intro n hn
  have h := certs ⟨n,by omega⟩
  change row20 _ _ _ n=2*(n:ℤ)*histogram _ _ _ n-_ at h
  unfold Valid
  rw [valid ⟨n,by omega⟩]
  convert h using 2
  apply Finset.sum_congr rfl
  intro i _
  rw [valid ⟨n-i.val,by omega⟩]

end BrickTwenty131
