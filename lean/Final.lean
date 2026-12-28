import Main
import Upper
namespace PFN
/-- Conder-Slinko conjecture for `g`: `g(n) = n` for every `n ≥ 7`. -/
theorem g_eq (n : Nat) (h : 7 ≤ n) : IsG n n := ⟨g_upper n,fun k hk => (lower n h k hk).1⟩
/-- `f(n)` is `n` or `n+1` for every `n ≥ 7`. -/
theorem f_eq_or (n : Nat) (h : 7 ≤ n) : IsF n n ∨ IsF n (n+1) := by
  by_cases s : Suff n n (fun _ => True)
  · exact Or.inl ⟨s,fun k hk => (lower n h k hk).2⟩
  · refine Or.inr ⟨f_upper n,fun k hk => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with g|g
    · exact (lower n h k g).2
    · rw [g]; exact s
end PFN
#print axioms PFN.g_eq
#print axioms PFN.f_eq_or
