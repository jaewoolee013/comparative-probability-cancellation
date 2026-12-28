import Logic
/- The weak relation is read as "at least as probable as". Its strict part
   is defined by negating the converse, since the weak relation is total. -/
namespace F7.Audit
structure Linear (L : Rel) : Prop where
  total : ∀ a b, Event a → Event b → L a b ∨ L b a
  anti : ∀ a b, Event a → Event b → L a b → L b a → a = b
  trans : ∀ a b c, Event a → Event b → Event c → L a b → L b c → L a c
  pos : ∀ a, Event a → a ≠ zero → ¬ L zero a
  common : ∀ a b c, Event a → Event b → Event c → Event (add a c) →
    Event (add b c) → (L a b ↔ L (add a c) (add b c))
def strict (L : Rel) : Rel := fun a b => ¬L b a
def weak (R : Rel) : Rel := fun a b => ¬R b a
theorem restore (R : Rel) : strict (weak R) = R := by
  funext a b
  simp [strict, weak]
theorem strict_part {L : Rel} (h : Linear L) {a b : V} (ea : Event a) (eb : Event b) :
    strict L a b ↔ L a b ∧ ¬L b a :=
  ⟨fun x => ⟨(h.total a b ea eb).resolve_right x,x⟩, fun h => h.2⟩
theorem fromWeak {L : Rel} (h : Linear L) : Comparative (strict L) := by
  refine ⟨h.pos,?_,?_,?_,?_⟩
  · intro a b ea eb ne
    by_cases t : L b a
    · exact Or.inr fun u => ne (h.anti a b ea eb u t)
    · exact Or.inl t
  · intro a b ea eb hab hba
    exact hba ((h.total a b ea eb).resolve_right hab)
  · intro a b c ea eb ec hab hbc hca
    exact hbc (h.trans c a b ec ea eb hca ((h.total a b ea eb).resolve_right hab))
  · intro a b c ea eb ec eac ebc
    exact not_congr (h.common b a c eb ea ec ebc eac)
theorem toWeak {R : Rel} (h : Comparative R) : Linear (weak R) := by
  refine ⟨?_,?_,?_,fun a ea ne hh => hh (h.positive a ea ne),?_⟩
  · intro a b ea eb
    by_cases t : R b a
    · exact Or.inr (h.asymm b a eb ea t)
    exact Or.inl t
  · intro a b ea eb hab hba
    exact Classical.byContradiction fun ne => hab ((h.total a b ea eb ne).resolve_left hba)
  · intro a b c ea eb ec hab hbc hca
    by_cases ne : a = b
    · subst b
      exact hbc hca
    exact hbc (h.trans c a b ec ea eb hca ((h.total a b ea eb ne).resolve_right hab))
  · intro a b c ea eb ec eac ebc
    exact not_congr (h.common b a c eb ea ec ebc eac)
def universe7 : V := ⟨1,1,1,1,1,1,1⟩
/-- The restriction to indicator vectors is a normalized finitely additive probability.
    Values on all of Z^7 describe the usual additive extension. -/
def Probability (L : Rel) : Prop :=
  ∃ u : V → Rat, u zero = 0 ∧ u universe7 = 1 ∧
    (∀ x y, u (add x y) = u x + u y) ∧
    (∀ x, Event x → x ≠ zero → 0 < u x) ∧
    (∀ a b, Event a → Event b → (L a b ↔ u b ≤ u a))
theorem normalizeScore {L : Rel} (h : Linear L) (w : Weighted (strict L)) :
    Probability L := by
  obtain ⟨p,hp⟩ := w
  have pos (a : V) (ea : Event a) (ne : a ≠ zero) : 0 < dot p a := by
    rw [← dot_zero p]
    exact (hp a zero ea emptyEvent).mp (h.pos a ea ne)
  have hq : 0 < (dot p universe7 : Rat) :=
    Rat.intCast_pos.mpr (pos _ (by simp [universe7,Event]) (by decide))
  let d : Rat := (dot p universe7 : Rat)⁻¹
  have hd : 0 < d := Rat.inv_pos.mpr hq
  refine ⟨fun a => (dot p a : Rat) * d, ?_, Rat.mul_inv_cancel _ (Rat.ne_of_gt hq), ?_, ?_, ?_⟩
  · simp only [dot_zero,Rat.intCast_zero,Rat.zero_mul]
  · intro a b
    simp only [dot_add, Rat.intCast_add,Rat.add_mul]
  · intro x ex nx
    exact Rat.mul_pos (Rat.intCast_pos.mpr (pos _ ex nx)) hd
  · intro a b ea eb
    rw [← Rat.not_lt, Rat.mul_lt_mul_right hd, Rat.intCast_lt_intCast, ← hp b a eb ea]
    simp [strict]
/-- Sign of an additive functional, e.g. a real probability vector acting on Z^7. -/
structure Functional (A : Type) [Zero A] [Add A] [LT A] (u : V → A) : Prop where
  at_zero : u zero = 0
  additivity : ∀ x y, u (add x y) = u x + u y
  positive_add : ∀ a b : A, 0 < a → 0 < b → 0 < a+b
  irreflexive : ¬(0 : A) < 0
theorem scale_pos {A : Type} [Zero A] [Add A] [LT A] {u : V → A} (f : Functional A u)
    {x : V} (h : 0 < u x) (k : Nat) (hk : 0 < k) : 0 < u (scale k x) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h0 : k = 0
    · subst k
      have eq : scale 1 x = x := by cases x; simp [scale]
      rw [eq]; exact h
    have eq : scale (k+1) x = add x (scale k x) := by
      simp only [scale,add,V.mk.injEq,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
      omega
    rw [eq,f.additivity]
    exact f.positive_add _ _ h (ih (by omega))
theorem noCancel {A : Type} [Zero A] [Add A] [LT A] {u : V → A} (f : Functional A u)
    {P : V → Prop} (hp : ∀ x, P x → 0 < u x) (k : Nat) : ¬ Cancel P k := by
  have aux (l : List Term) (hn : l ≠ []) (hv : Valid P l) : 0 < u (combine l) := by
    induction l with
    | nil => exact False.elim (hn rfl)
    | cons t l ih =>
      have ht := hv t (.head _)
      have hh := scale_pos f (hp _ ht.1) _ ht.2
      by_cases he : l = []
      · subst l
        have hz : combine [t] = scale t.2 t.1 := by simp [combine,add,zero]
        rw [hz]; exact hh
      rw [combine,f.additivity]
      exact f.positive_add _ _ hh (ih he (fun x hx => hv x (.tail _ hx)))
  rintro ⟨l,hn,_,hv,hz⟩
  have q := aux l hn hv
  rw [hz,f.at_zero] at q
  exact f.irreflexive q
theorem safeRat {L : Rel} (h : Probability L) (n : Nat) : ¬Violation (strict L) n := by
  obtain ⟨u,hz,_,ha,_,he⟩ := h
  have func : Functional Rat u := by
    refine ⟨hz,ha,?_,Rat.lt_irrefl⟩
    intro a b p q
    grind
  rw [violationIff]
  apply noCancel func
  rintro x ⟨a,b,ea,eb,hlt,rfl⟩
  have ineq : u b < u a := Rat.not_le.mp (fun t => hlt ((he b a eb ea).mpr t))
  have id : add b (diff a b) = a := by
    cases a
    simp only [diff,add,neg,V.mk.injEq]; omega
  apply (Rat.add_lt_add_left (c:=u b)).mp
  rw [Rat.add_zero, ← ha, id]
  exact ineq
#print axioms safeRat
#print axioms fromWeak
#print axioms toWeak
#print axioms normalizeScore
end F7.Audit
