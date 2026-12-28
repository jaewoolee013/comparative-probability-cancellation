import Final
import F9
import F10
import F11
import F12
import F13
import F14
namespace PFN
/-- the literal conjecture "`f(n) = g(n) = n` for all `n ≥ 7`" is false, although its `g` half is true -/
theorem conjecture_false : ¬ ∀ n, 7 ≤ n → IsF n n ∧ IsG n n := by
  intro h
  have a := (h 9 (by decide)).1
  exact f_9.2 9 (by decide) a.1
theorem f_values : IsF 9 10 ∧ IsF 10 11 ∧ IsF 11 12 ∧ IsF 12 13 ∧ IsF 13 14 ∧ IsF 14 15 :=
  ⟨f_9,f_10,f_11,f_12,f_13,f_14⟩
end PFN
#print axioms PFN.g_eq
#print axioms PFN.f_eq_or
#print axioms PFN.conjecture_false
#print axioms PFN.f_values
