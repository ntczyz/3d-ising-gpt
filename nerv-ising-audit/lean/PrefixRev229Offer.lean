import PrefixRev229Static
open IsingPort
noncomputable section
namespace Rev229

theorem sendCenter : ∃ F : Line, F.Laws ∧
    ∃ C H : F.R, ∀ r : Nat, F.le F.o (F.natural (r+1)) → ∃ m j : F.R,
      F.le (F.average r F.critical true (fun σ => F.spin true σ origin)) (F.mul C m) ∧
      F.le (F.natural (r+1)) j ∧ F.le (F.mul j (F.mul m m)) H :=
  ⟨CLMX437.CubicInput.Port.line,CLMX437.CubicInput.Port.laws,exportedCentral⟩

#print axioms sendCenter

end Rev229
