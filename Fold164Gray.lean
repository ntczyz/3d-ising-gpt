import Bridge160
import Corner160Cube
open Bridge160
namespace Fold164.Gray
variable {n : ℕ}

def low (i : Fin n) (x : Fin n → Bool) :=
  ∀ j : Fin n, i < j → x j = decide (j.val=i.val+1)

def link (x y : Fin n → Bool) :=
  ∃ i, x i ≠ y i ∧ (∀ j, j ≠ i → x j=y j) ∧ low i x

theorem low_succ (i : Fin n) (b : Bool) (x : Fin n → Bool) :
    low i.succ (Fin.cons b x) ↔ low i x := by
  constructor
  · intro h j hj
    simpa using h j.succ (Fin.succ_lt_succ_iff.mpr hj)
  · intro h j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp
    · simpa using h k

theorem gray_zero (n : ℕ) (i : Fin n) : gray n 0 i = false := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [gray,if_pos (by positivity)]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [ih]

theorem gray_last (n : ℕ) (i : Fin n) : gray n (2^n-1) i = decide (i.val=0) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have p : 0 < (2:ℕ)^n := by positivity
    rw [pow_succ,gray,if_neg (by omega),Nat.sub_self]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [gray_zero]

theorem low_front (b : Bool) (x : Fin n → Bool) :
    low 0 (Fin.cons b x) ↔ x=gray n (2^n-1) := by
  constructor
  · intro h
    funext i
    simpa [gray_last] using h i.succ (by simp)
  · rintro rfl j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp [gray_last]

theorem same (b : Bool) (x y : Fin n → Bool) :
    link (Fin.cons b x) (Fin.cons b y) ↔ link x y := by
  constructor
  · rintro ⟨i,h⟩
    revert h
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · rintro ⟨d,e,u⟩
      refine ⟨j,by simpa using d,?_,(low_succ ..).mp u⟩
      intro k ne
      simpa using e k.succ (by simpa using ne)
  · rintro ⟨i,d,e,u⟩
    refine ⟨i.succ,by simpa using d,?_,(low_succ ..).mpr u⟩
    intro k
    refine Fin.cases ?_ (fun j => ?_) k <;> simp
    exact e j


theorem across {b c : Bool} (ne : b ≠ c) (x y : Fin n → Bool) :
    link (Fin.cons b x) (Fin.cons c y) ↔
      x=gray n (2^n-1) ∧ y=gray n (2^n-1) := by
  constructor
  · rintro ⟨i,_,e,u⟩
    have i0 : i=0 := by
      by_contra h
      exact ne (by simpa using e 0 (Ne.symm h))
    subst i
    have xy : x=y := funext fun k => by simpa using e k.succ (Fin.succ_ne_zero _)
    exact ⟨(low_front ..).mp u,xy.symm.trans ((low_front ..).mp u)⟩
  · rintro ⟨rfl,rfl⟩
    refine ⟨0,by simpa using ne,?_,(low_front ..).mpr rfl⟩
    intro j
    refine Fin.cases ?_ (fun k => ?_) j <;> simp

theorem path {a b : ℕ} (ha : a<2^n) (hb : b<2^n) :
    link (gray n a) (gray n b) ↔ a+1=b ∨ b+1=a := by
  induction n generalizing a b with
  | zero =>
    simp only [pow_zero] at ha hb
    constructor
    · rintro ⟨i,_⟩
      exact i.elim0
    · omega
  | succ n ih =>
    have p : 0 < (2:ℕ)^n := by positivity
    rw [pow_succ] at ha hb
    have endpt (c : ℕ) (h : c<2^n) :
        gray n c=gray n (2^n-1) ↔ c=2^n-1 :=
      ⟨gray_inj h (by omega),congrArg _⟩
    rw [gray,gray]
    split <;> split
    · rw [same,ih (by omega) (by omega)]
    · rw [across (by decide),endpt _ (by omega),endpt _ (by omega)]
      omega
    · rw [across (by decide),endpt _ (by omega),endpt _ (by omega)]
      omega
    · rw [same,ih (by omega) (by omega)]
      omega

theorem onto (x : Fin n → Bool) : ∃ a : Fin (2^n), axis n a=x := by
  have g : Function.Bijective (axis n) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨axis_inj n,by simp [Fintype.card_fun]⟩
  exact g.2 x
#print axioms path
#print axioms onto
end Fold164.Gray



namespace Fold164.Gray
open Fold160
variable {n : ℕ}

theorem at_bit (x : Node n) (i : Fin n) : link x (toggle i x) ↔ low i x := by
  constructor
  · rintro ⟨k,d,_,u⟩
    have t : k=i := by
      by_contra h
      exact d (by simp [toggle,h])
    exact t ▸ u
  · intro h
    exact ⟨i,by cases b : x i <;> simp [toggle,b],fun j ne => by simp [toggle,ne],h⟩

theorem physical (a b : Fin (2^n)) (i : Fin n) (e : toggle i (axis n a)=axis n b) :
    low i (axis n a) ↔ a.val+1=b.val ∨ b.val+1=a.val := by
  rw [←at_bit,e]
  exact path a.isLt b.isLt

theorem exact_slot (x : Node n) (i : Fin n) :
    low i x ↔ ∃ a b : Fin (2^n), axis n a=x ∧ axis n b=toggle i x ∧
      (a.val+1=b.val ∨ b.val+1=a.val) := by
  constructor
  · obtain ⟨a,rfl⟩ := onto x
    obtain ⟨b,h⟩ := onto (toggle i (axis n a))
    exact fun g => ⟨a,b,rfl,h,(physical _ _ _ h.symm).mp g⟩
  · rintro ⟨a,b,rfl,h,d⟩
    exact (physical _ _ _ h.symm).mpr d

#print axioms physical
#print axioms exact_slot
end Fold164.Gray


