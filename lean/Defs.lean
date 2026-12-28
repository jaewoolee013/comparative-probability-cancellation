/-! Comparative probability orders on `n` atoms and the functions `f(n)`, `g(n)` of
Conder and Slinko (J. Math. Psych. 48 (2004)), stated for every `n`.
`R A B` is the strict comparison "A is more probable than B" of a linear order. -/
namespace PFN
abbrev Ev (n : Nat) := Fin n → Bool
def b2i (b : Bool) : Int := if b then 1 else 0
/-- strict linear comparative probability order -/
structure Comparative {n : Nat} (R : Ev n → Ev n → Prop) : Prop where
  asymm : ∀ A B, R A B → ¬ R B A
  trans : ∀ A B C, R A B → R B C → R A C
  total : ∀ A B, A ≠ B → R A B ∨ R B A
  positive : ∀ A, A ≠ (fun _ => false) → R A (fun _ => false)
  common : ∀ A B C : Ev n, (∀ i, ¬(A i = true ∧ C i = true)) → (∀ i, ¬(B i = true ∧ C i = true)) →
    (R (fun i => A i || C i) (fun i => B i || C i) ↔ R A B)
/-- weight of an event -/
def wt : {n : Nat} → (Fin n → Int) → Ev n → Int
  | 0, _, _ => 0
  | _+1, p, A => p 0 * b2i (A 0) + wt (fun i => p i.succ) (fun i => A i.succ)
def Representable {n : Nat} (R : Ev n → Ev n → Prop) : Prop :=
  ∃ p : Fin n → Int, (∀ i, 0 ≤ p i) ∧ ∀ A B, R A B ↔ wt p B < wt p A
/-- there is a nonzero nonnegative measure weakly compatible with the order -/
def Almost {n : Nat} (R : Ev n → Ev n → Prop) : Prop :=
  ∃ p : Fin n → Int, (∀ i, 0 ≤ p i) ∧ (∃ i, 0 < p i) ∧ ∀ A B, R A B → wt p B ≤ wt p A
abbrev Cmp (n : Nat) := (Ev n × Ev n) × Nat
def total {n : Nat} (l : List (Cmp n)) (i : Fin n) : Int :=
  (l.map fun t => (t.2 : Int) * (b2i (t.1.1 i) - b2i (t.1.2 i))).sum
/-- `m` distinct strict comparisons with positive integer multiplicities cancel;
the condition `C_m` is the negation. The width `m` counts comparisons, not multiplicities. -/
def Cancel {n : Nat} (R : Ev n → Ev n → Prop) (m : Nat) : Prop :=
  ∃ l : List (Cmp n), l.length = m ∧ (l.map (·.1)).Nodup ∧
    (∀ t ∈ l, R t.1.1 t.1.2 ∧ 0 < t.2) ∧ ∀ i, total l i = 0
/-- `C_4, ..., C_k` imply representability for all orders in the class `Q` -/
def Suff (n k : Nat) (Q : (Ev n → Ev n → Prop) → Prop) : Prop :=
  ∀ R : Ev n → Ev n → Prop, Comparative R → Q R → (∀ m, 4 ≤ m → m ≤ k → ¬ Cancel R m) → Representable R
def IsLeast (P : Nat → Prop) (k : Nat) : Prop := P k ∧ ∀ j, j < k → ¬ P j
/-- `k = f(n)` -/
def IsF (n k : Nat) : Prop := IsLeast (fun k => Suff n k fun _ => True) k
/-- `k = g(n)` -/
def IsG (n k : Nat) : Prop := IsLeast (fun k => Suff n k fun R => Almost R) k
end PFN
