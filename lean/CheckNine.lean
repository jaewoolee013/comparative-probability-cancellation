/- Independent restatement. Only imports proofs needed for the main question.
No result at n=10,...,14, nor the source's Refute module, is used. -/
import F9
import Final
namespace Audit
open PFN
abbrev R := Flip 9 VX9 VC9

theorem witness :
    Comparative R ∧ (∀ k, 1 ≤ k → k ≤ 9 → ¬ Cancel R k) ∧
    Cancel R 10 ∧ ¬ Almost R ∧ ¬ Representable R := by
  have h := mk_fast lin9 pack9 tree9
  have small : ∀ k, 4 ≤ k → k ≤ 9 → ¬ Cancel R k :=
    fun k _ hk => h.noCancel k (by omega) hk
  refine ⟨h.comparative,h.noCancel,?_,?_,h.notRep⟩
  · apply Classical.byContradiction
    intro none
    apply h.notRep
    apply f_upper 9 R h.comparative trivial
    intro m lo hi
    by_cases eq : m = 10
    · subst m; exact none
    · exact small m lo (by omega)
  · intro weak
    exact h.notRep (g_upper 9 R h.comparative weak small)

theorem exact_width : IsF 9 10 ∧ IsG 9 9 := by
  refine ⟨⟨f_upper 9,?_⟩,g_eq 9 (by decide)⟩
  intro j hj sj
  obtain ⟨c,nc,_,_,notRep⟩ := witness
  exact notRep (sj R c trivial (fun m _ _ => nc m (by omega) (by omega)))

theorem answer : (∀ n, 7 ≤ n → IsG n n) ∧
    (¬ ∀ n, 7 ≤ n → IsF n n) ∧
    (¬ ∀ n, 7 ≤ n → IsF n n ∧ IsG n n) := by
  have neg : ¬ ∀ n, 7 ≤ n → IsF n n := fun h =>
    exact_width.1.2 9 (by decide) (h 9 (by decide)).1
  exact ⟨g_eq,neg,fun h => neg (fun n hn => (h n hn).1)⟩
end Audit
#print axioms Audit.witness
#print axioms Audit.exact_width
#print axioms Audit.answer
