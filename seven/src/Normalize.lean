import Events
namespace F7
set_option maxHeartbeats 3000000
-- A relabeling here is an involution exchanging two adjacent coordinates.
structure Swap (s : V → V) : Prop where
  inv : ∀ x, s (s x) = x
  z : s zero = zero
  plus : ∀ x y, s (add x y) = add (s x) (s y)
  minus : ∀ x, s (neg x) = neg (s x)
  times : ∀ k x, s (scale k x) = scale k (s x)
  inner : ∀ p x, dot (s p) x = dot p (s x)
  onEvent : ∀ x, Event (s x) ↔ Event x
  onLegal : ∀ x, legal (s x) = true ↔ legal x = true

def Bad (P : V → Prop) := Raw P ∧ ¬ Represents P ∧ ¬ Cancel P 7
variable {s : V → V} {P : V → Prop}
theorem swapRaw (a : Swap s) (c : Raw P) : Raw (fun x => P (s x)) where
  domain := fun x hx => (a.onLegal _).mp (c.domain _ hx)
  positive := by
    intro x e n
    apply c.positive _ ((a.onEvent _).mpr e)
    intro he
    apply n
    rw [← a.inv x,he,a.z]
  total := by
    intro x hx
    rw [a.minus]
    exact c.total _ ((a.onLegal x).mpr hx)
  asymm := by
    intro x h k
    rw [a.minus] at k
    exact c.asymm _ h k
  closed := by
    intro x y hx hy hh
    rw [a.plus]
    apply c.closed _ _ hx hy
    rw [← a.plus]
    exact (a.onLegal _).mpr hh
theorem swapCombine (a : Swap s) (l : List Term) :
    combine (l.map (fun t => (s t.1,t.2))) = s (combine l) := by
  induction l with
  | nil => exact a.z.symm
  | cons t l ih =>
    cases t
    simp only [List.map_cons,combine,a.plus,a.times,ih]
theorem swapBad (a : Swap s) (b : Bad P) : Bad (fun x => P (s x)) := by
  refine ⟨swapRaw a b.1,?_,?_⟩
  · rintro ⟨p,h⟩
    apply b.2.1
    refine ⟨s p,fun x hx => ?_⟩
    rw [a.inner]
    exact h (s x) (by change P (s (s x)); rw [a.inv];exact hx)
  · rintro ⟨l,hn,hl,h,hz⟩
    apply b.2.2
    refine ⟨l.map (fun t => (s t.1,t.2)),by simp [hn],by simpa using hl,?_,?_⟩
    · intro t ht
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
      exact h u hu
    · rw [swapCombine a,hz,a.z]
open Classical in
noncomputable def cnt (P : V → Prop) (x : V) : Nat := if P x then 1 else 0

def r01 : V := ⟨-1,1,0,0,0,0,0⟩
def r02 : V := ⟨-1,0,1,0,0,0,0⟩
def r03 : V := ⟨-1,0,0,1,0,0,0⟩
def r04 : V := ⟨-1,0,0,0,1,0,0⟩
def r05 : V := ⟨-1,0,0,0,0,1,0⟩
def r06 : V := ⟨-1,0,0,0,0,0,1⟩
def r12 : V := ⟨0,-1,1,0,0,0,0⟩
def r13 : V := ⟨0,-1,0,1,0,0,0⟩
def r14 : V := ⟨0,-1,0,0,1,0,0⟩
def r15 : V := ⟨0,-1,0,0,0,1,0⟩
def r16 : V := ⟨0,-1,0,0,0,0,1⟩
def r23 : V := ⟨0,0,-1,1,0,0,0⟩
def r24 : V := ⟨0,0,-1,0,1,0,0⟩
def r25 : V := ⟨0,0,-1,0,0,1,0⟩
def r26 : V := ⟨0,0,-1,0,0,0,1⟩
def r34 : V := ⟨0,0,0,-1,1,0,0⟩
def r35 : V := ⟨0,0,0,-1,0,1,0⟩
def r36 : V := ⟨0,0,0,-1,0,0,1⟩
def r45 : V := ⟨0,0,0,0,-1,1,0⟩
def r46 : V := ⟨0,0,0,0,-1,0,1⟩
def r56 : V := ⟨0,0,0,0,0,-1,1⟩
noncomputable def inversions (P : V → Prop) :=
  cnt P r01 + cnt P r02 + cnt P r03 + cnt P r04 + cnt P r05 + cnt P r06 + cnt P r12 + cnt P r13 + cnt P r14 + cnt P r15 + cnt P r16 + cnt P r23 + cnt P r24 + cnt P r25 + cnt P r26 + cnt P r34 + cnt P r35 + cnt P r36 + cnt P r45 + cnt P r46 + cnt P r56
def s0 (x : V) : V := ⟨x.b,x.a,x.c,x.d,x.e,x.f,x.g⟩
theorem swap0 : Swap s0 where
  inv := by intros; rfl
  z := rfl
  plus := by intros; rfl
  minus := by intros; rfl
  times := by intros; rfl
  inner := by intro p x; simp only [dot,s0];omega
  onEvent := by intro x; simp only [Event,s0,and_assoc,and_left_comm]
  onLegal := by
    intro x
    have nz : s0 x ≠ zero ↔ x ≠ zero := by
      cases x; simp only [s0,zero,ne_eq,V.mk.injEq,and_left_comm]
    simp only [legal,Bool.and_eq_true,bne_iff_ne,nz]
    simp [trits,s0,and_assoc,and_left_comm,and_comm]
theorem decrease0 (c : Raw P) (h : P r01) : inversions (fun x => P (s0 x)) < inversions P := by
  have one : cnt P r01 = 1 := by simp [cnt,h]
  have none : cnt P (neg r01) = 0 := by simp [cnt,c.asymm _ h]
  change cnt P (neg r01) + cnt P r12 + cnt P r13 + cnt P r14 + cnt P r15 + cnt P r16 + cnt P r02 + cnt P r03 + cnt P r04 + cnt P r05 + cnt P r06 + cnt P r23 + cnt P r24 + cnt P r25 + cnt P r26 + cnt P r34 + cnt P r35 + cnt P r36 + cnt P r45 + cnt P r46 + cnt P r56 < inversions P
  unfold inversions
  omega
def s1 (x : V) : V := ⟨x.a,x.c,x.b,x.d,x.e,x.f,x.g⟩
theorem swap1 : Swap s1 where
  inv := by intros; rfl
  z := rfl
  plus := by intros; rfl
  minus := by intros; rfl
  times := by intros; rfl
  inner := by intro p x; simp only [dot,s1];omega
  onEvent := by intro x; simp only [Event,s1,and_assoc,and_left_comm]
  onLegal := by
    intro x
    have nz : s1 x ≠ zero ↔ x ≠ zero := by
      cases x; simp only [s1,zero,ne_eq,V.mk.injEq,and_left_comm]
    simp only [legal,Bool.and_eq_true,bne_iff_ne,nz]
    simp [trits,s1,and_assoc,and_left_comm,and_comm]
theorem decrease1 (c : Raw P) (h : P r12) : inversions (fun x => P (s1 x)) < inversions P := by
  have one : cnt P r12 = 1 := by simp [cnt,h]
  have none : cnt P (neg r12) = 0 := by simp [cnt,c.asymm _ h]
  change cnt P r02 + cnt P r01 + cnt P r03 + cnt P r04 + cnt P r05 + cnt P r06 + cnt P (neg r12) + cnt P r23 + cnt P r24 + cnt P r25 + cnt P r26 + cnt P r13 + cnt P r14 + cnt P r15 + cnt P r16 + cnt P r34 + cnt P r35 + cnt P r36 + cnt P r45 + cnt P r46 + cnt P r56 < inversions P
  unfold inversions
  omega
def s2 (x : V) : V := ⟨x.a,x.b,x.d,x.c,x.e,x.f,x.g⟩
theorem swap2 : Swap s2 where
  inv := by intros; rfl
  z := rfl
  plus := by intros; rfl
  minus := by intros; rfl
  times := by intros; rfl
  inner := by intro p x; simp only [dot,s2];omega
  onEvent := by intro x; simp only [Event,s2,and_assoc,and_left_comm]
  onLegal := by
    intro x
    have nz : s2 x ≠ zero ↔ x ≠ zero := by
      cases x; simp only [s2,zero,ne_eq,V.mk.injEq,and_left_comm]
    simp only [legal,Bool.and_eq_true,bne_iff_ne,nz]
    simp [trits,s2,and_assoc,and_left_comm,and_comm]
theorem decrease2 (c : Raw P) (h : P r23) : inversions (fun x => P (s2 x)) < inversions P := by
  have one : cnt P r23 = 1 := by simp [cnt,h]
  have none : cnt P (neg r23) = 0 := by simp [cnt,c.asymm _ h]
  change cnt P r01 + cnt P r03 + cnt P r02 + cnt P r04 + cnt P r05 + cnt P r06 + cnt P r13 + cnt P r12 + cnt P r14 + cnt P r15 + cnt P r16 + cnt P (neg r23) + cnt P r34 + cnt P r35 + cnt P r36 + cnt P r24 + cnt P r25 + cnt P r26 + cnt P r45 + cnt P r46 + cnt P r56 < inversions P
  unfold inversions
  omega
def s3 (x : V) : V := ⟨x.a,x.b,x.c,x.e,x.d,x.f,x.g⟩
theorem swap3 : Swap s3 where
  inv := by intros; rfl
  z := rfl
  plus := by intros; rfl
  minus := by intros; rfl
  times := by intros; rfl
  inner := by intro p x; simp only [dot,s3];omega
  onEvent := by intro x; simp only [Event,s3,and_assoc,and_left_comm]
  onLegal := by
    intro x
    have nz : s3 x ≠ zero ↔ x ≠ zero := by
      cases x; simp only [s3,zero,ne_eq,V.mk.injEq,and_left_comm]
    simp only [legal,Bool.and_eq_true,bne_iff_ne,nz]
    simp [trits,s3,and_assoc,and_left_comm,and_comm]
theorem decrease3 (c : Raw P) (h : P r34) : inversions (fun x => P (s3 x)) < inversions P := by
  have one : cnt P r34 = 1 := by simp [cnt,h]
  have none : cnt P (neg r34) = 0 := by simp [cnt,c.asymm _ h]
  change cnt P r01 + cnt P r02 + cnt P r04 + cnt P r03 + cnt P r05 + cnt P r06 + cnt P r12 + cnt P r14 + cnt P r13 + cnt P r15 + cnt P r16 + cnt P r24 + cnt P r23 + cnt P r25 + cnt P r26 + cnt P (neg r34) + cnt P r45 + cnt P r46 + cnt P r35 + cnt P r36 + cnt P r56 < inversions P
  unfold inversions
  omega
def s4 (x : V) : V := ⟨x.a,x.b,x.c,x.d,x.f,x.e,x.g⟩
theorem swap4 : Swap s4 where
  inv := by intros; rfl
  z := rfl
  plus := by intros; rfl
  minus := by intros; rfl
  times := by intros; rfl
  inner := by intro p x; simp only [dot,s4];omega
  onEvent := by intro x; simp only [Event,s4,and_assoc,and_left_comm]
  onLegal := by
    intro x
    have nz : s4 x ≠ zero ↔ x ≠ zero := by
      cases x; simp only [s4,zero,ne_eq,V.mk.injEq,and_left_comm]
    simp only [legal,Bool.and_eq_true,bne_iff_ne,nz]
    simp [trits,s4,and_assoc,and_left_comm,and_comm]
theorem decrease4 (c : Raw P) (h : P r45) : inversions (fun x => P (s4 x)) < inversions P := by
  have one : cnt P r45 = 1 := by simp [cnt,h]
  have none : cnt P (neg r45) = 0 := by simp [cnt,c.asymm _ h]
  change cnt P r01 + cnt P r02 + cnt P r03 + cnt P r05 + cnt P r04 + cnt P r06 + cnt P r12 + cnt P r13 + cnt P r15 + cnt P r14 + cnt P r16 + cnt P r23 + cnt P r25 + cnt P r24 + cnt P r26 + cnt P r35 + cnt P r34 + cnt P r36 + cnt P (neg r45) + cnt P r56 + cnt P r46 < inversions P
  unfold inversions
  omega
def s5 (x : V) : V := ⟨x.a,x.b,x.c,x.d,x.e,x.g,x.f⟩
theorem swap5 : Swap s5 where
  inv := by intros; rfl
  z := rfl
  plus := by intros; rfl
  minus := by intros; rfl
  times := by intros; rfl
  inner := by intro p x; simp only [dot,s5];omega
  onEvent := by intro x; simp only [Event,s5,and_assoc,and_left_comm,and_comm]
  onLegal := by
    intro x
    have nz : s5 x ≠ zero ↔ x ≠ zero := by
      cases x; simp only [s5,zero,ne_eq,V.mk.injEq,and_comm]
    simp only [legal,Bool.and_eq_true,bne_iff_ne,nz]
    simp [trits,s5,and_assoc,and_left_comm,and_comm]
theorem decrease5 (c : Raw P) (h : P r56) : inversions (fun x => P (s5 x)) < inversions P := by
  have one : cnt P r56 = 1 := by simp [cnt,h]
  have none : cnt P (neg r56) = 0 := by simp [cnt,c.asymm _ h]
  change cnt P r01 + cnt P r02 + cnt P r03 + cnt P r04 + cnt P r06 + cnt P r05 + cnt P r12 + cnt P r13 + cnt P r14 + cnt P r16 + cnt P r15 + cnt P r23 + cnt P r24 + cnt P r26 + cnt P r25 + cnt P r34 + cnt P r36 + cnt P r35 + cnt P r46 + cnt P r45 + cnt P (neg r56) < inversions P
  unfold inversions
  omega
theorem noBad (bound : Suffices 7) (n : Nat) (P : V → Prop) (bad : Bad P)
    (hn : inversions P = n) : False := by
  induction n using Nat.strongRecOn generalizing P with
  | ind n ih =>
    have c := bad.1
    have h0 : P (neg r01) := by
      rcases c.total r01 (by decide) with h|h
      · exfalso; exact ih _ (hn ▸ decrease0 c h) _ (swapBad swap0 bad) rfl
      · exact h
    have h1 : P (neg r12) := by
      rcases c.total r12 (by decide) with h|h
      · exfalso; exact ih _ (hn ▸ decrease1 c h) _ (swapBad swap1 bad) rfl
      · exact h
    have h2 : P (neg r23) := by
      rcases c.total r23 (by decide) with h|h
      · exfalso; exact ih _ (hn ▸ decrease2 c h) _ (swapBad swap2 bad) rfl
      · exact h
    have h3 : P (neg r34) := by
      rcases c.total r34 (by decide) with h|h
      · exfalso; exact ih _ (hn ▸ decrease3 c h) _ (swapBad swap3 bad) rfl
      · exact h
    have h4 : P (neg r45) := by
      rcases c.total r45 (by decide) with h|h
      · exfalso; exact ih _ (hn ▸ decrease4 c h) _ (swapBad swap4 bad) rfl
      · exact h
    have h5 : P (neg r56) := by
      rcases c.total r56 (by decide) with h|h
      · exfalso; exact ih _ (hn ▸ decrease5 c h) _ (swapBad swap5 bad) rfl
      · exact h
    have cn : Cone P := by
      refine ⟨c.domain,?_,c.total,c.asymm,c.closed⟩
      intro i hi
      simp only [init,List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · rw [vec_eq (by decide)]
        exact c.positive _ (by unfold Event; decide +kernel) (by decide +kernel)
      · rw [vec_eq (by decide)]
        exact c.positive _ (by unfold Event; decide +kernel) (by decide +kernel)
      · rw [vec_eq (by decide)]
        exact c.positive _ (by unfold Event; decide +kernel) (by decide +kernel)
      · rw [vec_eq (by decide)]
        exact c.positive _ (by unfold Event; decide +kernel) (by decide +kernel)
      · rw [vec_eq (by decide)]
        exact c.positive _ (by unfold Event; decide +kernel) (by decide +kernel)
      · rw [vec_eq (by decide)]
        exact c.positive _ (by unfold Event; decide +kernel) (by decide +kernel)
      · rw [vec_eq (by decide)]
        exact c.positive _ (by unfold Event; decide +kernel) (by decide +kernel)
      · rw [vec_eq (by decide)]
        exact h0
      · rw [vec_eq (by decide)]
        exact h1
      · rw [vec_eq (by decide)]
        exact h2
      · rw [vec_eq (by decide)]
        exact h3
      · rw [vec_eq (by decide)]
        exact h4
      · rw [vec_eq (by decide)]
        exact h5
    exact bad.2.2 (bound P cn bad.2.1)

theorem upperEvents (bound : Suffices 7) : EventSuffices 7 := by
  intro R c nr
  rw [weightEquiv c] at nr
  apply Classical.byContradiction
  intro no
  exact noBad bound _ (Signed R) ⟨rawOfComparative c,nr,no⟩ rfl
#print axioms upperEvents
end F7
