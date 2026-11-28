namespace Trial16Inverse

-- The lower three bits are the incidences of chains A, B, C.
def evenOwners (p : Nat) : Bool :=
  ((p.testBit 0 != p.testBit 1) != p.testBit 2) == false

def channels (ac bc : Bool) : List Nat :=
  [0, 3] ++ (if ac then [5] else []) ++ (if bc then [6] else [])

-- The split copy projector at a shared physical site is exact, with no
-- multiplicity. Incoming and outgoing port masks must have equal total parity.
theorem recoverVertex :
    ∀ i j : Fin 8, (((channels true true).filter
      (fun s => (i.val ^^^ s) == j.val)).length =
      if evenOwners i.val == evenOwners j.val then 1 else 0) := by decide

-- Distinct local channels remain distinguishable under each ablation.
theorem exactChannel :
    ∀ (ac bc : Bool) (i j : Fin 8), (((channels ac bc).filter
      (fun s => (i.val ^^^ s) == j.val)).length =
      if (channels ac bc).contains (i.val ^^^ j.val) then 1 else 0) := by decide

end Trial16Inverse

