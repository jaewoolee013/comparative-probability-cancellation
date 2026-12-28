import Tops
import Direct
namespace PFN
theorem ext_all (n : Nat) (h : 7 ≤ n) : ∃ p X, Ext n p X := by
  by_cases h12 : n < 12
  · have : n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,_,ext7⟩
    · exact ⟨_,_,ext8⟩
    · exact ⟨_,_,ext9⟩
    · exact ⟨_,_,ext10⟩
    · exact ⟨_,_,ext11⟩
  · have fin : ∀ t K, (∃ q d U, Up (t+4*K) q d U) → n = t+4*K+5 → ∃ p X, Ext n p X := by
      rintro t K ⟨q,d,U,H⟩ rfl
      exact ⟨_,_,H.close⟩
    have : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases this with r|r|r|r
    · exact fin 7 ((n-12)/4) (top7.all _) (by omega)
    · exact fin 8 ((n-13)/4) (top8.all _) (by omega)
    · exact fin 9 ((n-14)/4) (top9.all _) (by omega)
    · exact fin 10 ((n-15)/4) (top10.all _) (by omega)
/-- for every `n ≥ 7`, `C_4, ..., C_k` with `k < n` do not suffice, even for almost representable orders -/
theorem lower (n : Nat) (h : 7 ≤ n) (k : Nat) (hk : k < n) :
    ¬ Suff n k (fun R => Almost R) ∧ ¬ Suff n k (fun _ => True) := by
  obtain ⟨p,X,E⟩ := ext_all n h
  exact E.lower (by omega) k hk
end PFN
#print axioms PFN.lower
