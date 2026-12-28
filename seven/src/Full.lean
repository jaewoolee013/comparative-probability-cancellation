import Top
import Logic
/-! `F7.Width 7` and the cancellation criterion, with no compiled evaluation anywhere. -/
namespace F7
theorem coverInit : Cover init := Star.cover_of Star.root
/-- The minimum universal bound counts distinct ordered event pairs,
    not the total of their positive integer coefficients. -/
theorem seven : Width 7 := conditionalWidth coverInit
/-- Additive representation is equivalent to passing all cancellation
    tests with at most seven distinct comparisons. -/
theorem criterion (R : Rel) (c : Comparative R) : Weighted R ↔ ¬ Violation R 7 := by
  constructor
  · intro h v
    exact cancelExcludes ((violationIff R 7).mp v) ((weightEquiv c).mp h)
  · intro h
    apply Classical.byContradiction
    intro nr
    exact h (seven.1 R c nr)
#check @seven
#check @criterion
#print axioms coverInit
#print axioms seven
#print axioms criterion
end F7
