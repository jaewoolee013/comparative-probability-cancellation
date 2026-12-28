import Paper
import BridgeCore
namespace F7.Audit
/-- Every additive score that is strictly positive on signed comparisons
    implies the existence of a normalized rational probability score. -/
theorem fromFunctional {L : Rel} (h : Linear L) {A : Type} [Zero A] [Add A] [LT A]
    {u : V → A} (f : Functional A u) (hp : ∀ a b, Event a → Event b → strict L a b → 0 < u (diff a b)) :
    Probability L := by
  apply normalizeScore h
  apply (criterion _ (fromWeak h)).mpr
  rw [violationIff]
  apply noCancel f
  rintro x ⟨a,b,ea,eb,hab,rfl⟩
  exact hp a b ea eb hab
theorem equiv {L : Rel} (h : Linear L) : Probability L ↔ Weighted (strict L) :=
  ⟨fun p => (criterion _ (fromWeak h)).mpr (safeRat p 7), normalizeScore h⟩
def BoundQ (k : Nat) := ∀ L, Linear L →
    (∀ m, 4 ≤ m → m ≤ k → ¬Paper.Fails (strict L) m) → Probability L
theorem boundEquiv (k : Nat) : BoundQ k ↔ Paper.Bound k := by
  constructor
  · intro b R c hm
    have h := toWeak c
    have w := (equiv h).mp (b _ h (by rw [restore]; exact hm))
    rw [restore] at w
    exact w
  · intro b L h hm
    exact normalizeScore h (b _ (fromWeak h) hm)
theorem f7_normalized : BoundQ 7 ∧ ∀ k : Nat, 0 < k → k < 7 → ¬BoundQ k :=
  ⟨(boundEquiv 7).mpr Paper.f_seven.1, fun k _ hk h => Paper.f_seven.2 k hk ((boundEquiv k).mp h)⟩
#print axioms fromFunctional
#print axioms equiv
#print axioms boundEquiv
#print axioms f7_normalized
end F7.Audit
