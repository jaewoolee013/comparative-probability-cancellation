import Lower
namespace F7
set_option maxHeartbeats 2000000
/-- Indicator vector of a subset of the seven atoms. -/
def Event (x : V) : Prop :=
  (0 ≤ x.a ∧ x.a ≤ 1) ∧ (0 ≤ x.b ∧ x.b ≤ 1) ∧ (0 ≤ x.c ∧ x.c ≤ 1) ∧
  (0 ≤ x.d ∧ x.d ≤ 1) ∧ (0 ≤ x.e ∧ x.e ≤ 1) ∧ (0 ≤ x.f ∧ x.f ≤ 1) ∧ (0 ≤ x.g ∧ x.g ≤ 1)
def diff (x y : V) := add x (neg y)
abbrev Rel := V → V → Prop
/-- Strict linear comparative probability. The last two event premises for common
    say exactly that adding c to either event gives a disjoint union. -/
structure Comparative (R : Rel) : Prop where
  positive : ∀ a, Event a → a ≠ zero → R a zero
  total : ∀ a b, Event a → Event b → a ≠ b → R a b ∨ R b a
  asymm : ∀ a b, Event a → Event b → R a b → ¬ R b a
  trans : ∀ a b c, Event a → Event b → Event c → R a b → R b c → R a c
  common : ∀ a b c, Event a → Event b → Event c → Event (add a c) →
    Event (add b c) → (R a b ↔ R (add a c) (add b c))
def Signed (R : Rel) (x : V) :=
  ∃ a b, Event a ∧ Event b ∧ R a b ∧ diff a b = x
def Weighted (R : Rel) :=
  ∃ p : V, ∀ a b, Event a → Event b → (R a b ↔ dot p b < dot p a)
def EventSuffices (n : Nat) :=
  ∀ R, Comparative R → ¬ Weighted R → Cancel (Signed R) n
def EventWidth (n : Nat) := EventSuffices n ∧ ∀ k, k < n → ¬ EventSuffices k

structure Raw (P : V → Prop) : Prop where
  domain : ∀ x, P x → legal x = true
  positive : ∀ x, Event x → x ≠ zero → P x
  total : ∀ x, legal x = true → P x ∨ P (neg x)
  asymm : ∀ x, P x → ¬P (neg x)
  closed : ∀ x y, P x → P y → legal (add x y) = true → P (add x y)

theorem emptyEvent : Event zero := by simp [Event,zero]
theorem diffZero (a : V) : diff a zero = a := by simp [diff,zero,add,neg]
theorem selfDiff (a : V) : diff a a = zero := by
  simp only [diff,add,neg,zero,V.mk.injEq]
  repeat' apply And.intro
  all_goals omega
theorem diffNeg (a b : V) : diff b a = neg (diff a b) := by
  simp only [diff,add,neg,V.mk.injEq]
  repeat' apply And.intro
  all_goals omega
theorem diffTrans (a b c : V) : add (diff a b) (diff b c) = diff a c := by
  simp only [add,diff,neg,V.mk.injEq]
  repeat' apply And.intro
  all_goals omega
theorem diffCommon (a b c : V) : diff (add a c) (add b c) = diff a b := by
  simp only [add,diff,neg,V.mk.injEq]
  repeat' apply And.intro
  all_goals omega
theorem diffLegal {a b : V} (ha : Event a) (hb : Event b) (hn : a ≠ b) :
    legal (diff a b) = true := by
  have h : diff a b ≠ zero := by
    intro e
    apply hn
    cases a; cases b
    simp only [diff,add,neg,zero,V.mk.injEq] at e ⊢
    repeat' apply And.intro
    all_goals omega
  simp only [legal,Bool.and_eq_true,bne_iff_ne]
  refine ⟨?_,h⟩
  simp [trits,diff,add,neg]
  unfold Event at ha hb
  repeat' apply And.intro
  all_goals omega

def meet (x y : V) : V :=
  ⟨min x.a y.a,min x.b y.b,min x.c y.c,min x.d y.d,min x.e y.e,min x.f y.f,min x.g y.g⟩
def left (x : V) : V :=
  ⟨max x.a 0,max x.b 0,max x.c 0,max x.d 0,max x.e 0,max x.f 0,max x.g 0⟩
def mid (x y : V) : V :=
  ⟨max (-x.a) (max 0 y.a),max (-x.b) (max 0 y.b),max (-x.c) (max 0 y.c),
   max (-x.d) (max 0 y.d),max (-x.e) (max 0 y.e),max (-x.f) (max 0 y.f),max (-x.g) (max 0 y.g)⟩

theorem sides {x : V} (hx : legal x = true) :
    Event (left x) ∧ Event (left (neg x)) ∧ diff (left x) (left (neg x)) = x := by
  cases x
  have ht := (Bool.and_eq_true _ _ |>.mp hx).1
  simp [trits] at ht
  simp only [Event,left,diff,add,neg,V.mk.injEq]
  repeat' apply And.intro
  all_goals omega
theorem shared {a b : V} (ha : Event a) (hb : Event b) :
    Event (meet a b) ∧ add (left (diff a b)) (meet a b) = a ∧
    add (left (neg (diff a b))) (meet a b) = b := by
  cases a; cases b
  simp only [Event,meet,left,diff,add,neg,V.mk.injEq] at ha hb ⊢
  repeat' apply And.intro
  all_goals omega
theorem middle {x y : V} (hx : legal x = true) (hy : legal y = true)
    (hs : legal (add x y) = true) :
    Event (mid x y) ∧ Event (add x (mid x y)) ∧ Event (diff (mid x y) y) := by
  have tx := (Bool.and_eq_true _ _ |>.mp hx).1
  have ty := (Bool.and_eq_true _ _ |>.mp hy).1
  have ts := (Bool.and_eq_true _ _ |>.mp hs).1
  simp [trits,add] at tx ty ts
  simp only [Event,add,mid,diff,neg]
  repeat' apply And.intro
  all_goals omega

variable {R : Rel}
theorem compNe (c : Comparative R) {a b : V} (ha : Event a) (hb : Event b) (r : R a b) : a ≠ b := by
  rintro rfl
  exact c.asymm _ _ ha hb r r
theorem canonical (c : Comparative R) {a b : V} (ha : Event a) (hb : Event b) (ne : a ≠ b) :
    R (left (diff a b)) (left (neg (diff a b))) ↔ R a b := by
  obtain ⟨hl,hr,_⟩ := sides (diffLegal ha hb ne)
  obtain ⟨hm,al,ar⟩ := shared ha hb
  have r := c.common _ _ _ hl hr hm (al.symm ▸ ha) (ar.symm ▸ hb)
  rwa [al,ar] at r
theorem signedLegal (c : Comparative R) {x : V} (h : Signed R x) : legal x = true := by
  obtain ⟨a,b,ha,hb,r,rfl⟩ := h
  exact diffLegal ha hb (compNe c ha hb r)
theorem back (c : Comparative R) {a b : V} (ha : Event a) (hb : Event b)
    (h : Signed R (diff a b)) : R a b := by
  have ne : a ≠ b := by
    intro he
    have hl := signedLegal c h
    have hz : diff a b = zero := by rw [he,selfDiff]
    simp [hz,legal] at hl
  obtain ⟨u,v,hu,hv,r,e⟩ := h
  have z := (canonical c hu hv (compNe c hu hv r)).mpr r
  rw [e] at z
  exact (canonical c ha hb ne).mp z
theorem rawOfComparative (c : Comparative R) : Raw (Signed R) where
  domain := fun _ h => signedLegal c h
  positive := fun x h n => ⟨x,zero,h,emptyEvent,c.positive _ h n,diffZero _⟩
  total := by
    intro x hx
    obtain ⟨hl,hr,e⟩ := sides hx
    have ne : left x ≠ left (neg x) := by
      intro he
      rw [← e,he] at hx
      simp [legal,selfDiff] at hx
    rcases c.total _ _ hl hr ne with h|h
    · exact Or.inl ⟨_,_,hl,hr,h,e⟩
    · exact Or.inr ⟨_,_,hr,hl,h,by rw [diffNeg,e]⟩
  asymm := by
    rintro _ ⟨a,b,ha,hb,r,rfl⟩ hn
    rw [←diffNeg] at hn
    exact c.asymm _ _ ha hb r (back c hb ha hn)
  closed := by
    intro x y hx hy hs
    obtain ⟨hm,ha,hb⟩ := middle (signedLegal c hx) (signedLegal c hy) hs
    have e1 : diff (add x (mid x y)) (mid x y) = x := by
      cases x
      simp only [diff,add,neg,V.mk.injEq]
      repeat' apply And.intro
      all_goals omega
    have e2 : diff (mid x y) (diff (mid x y) y) = y := by
      cases y
      simp only [diff,add,neg,V.mk.injEq]
      repeat' apply And.intro
      all_goals omega
    have r1 := back c ha hm (by rw [e1];exact hx)
    have r2 := back c hm hb (by rw [e2];exact hy)
    exact ⟨_,_,ha,hb,c.trans _ _ _ ha hm hb r1 r2,by rw [←diffTrans _ (mid x y) _,e1,e2]⟩
theorem weightEquiv (c : Comparative R) : Weighted R ↔ Represents (Signed R) := by
  constructor
  · rintro ⟨p,h⟩
    refine ⟨p,?_⟩
    rintro _ ⟨a,b,ha,hb,r,rfl⟩
    have hl := (h _ _ ha hb).mp r
    rw [diff,dot_add,posdot_neg]; omega
  · rintro ⟨p,h⟩
    have one (a b : V) (ha : Event a) (hb : Event b) (r : R a b) : dot p b < dot p a := by
      have hl := h (diff a b) ⟨a,b,ha,hb,r,rfl⟩
      rw [diff,dot_add,posdot_neg] at hl; omega
    refine ⟨p,fun a b ha hb => ⟨one a b ha hb,?_⟩⟩
    intro ht
    have ne : a ≠ b := by rintro rfl; omega
    rcases c.total _ _ ha hb ne with r|r
    · exact r
    · have := one b a hb ha r
      omega

def fromSign (P : V → Prop) : Rel := fun a b => P (diff a b)
theorem compOfRaw {P : V → Prop} (c : Raw P) : Comparative (fromSign P) where
  positive := by
    intro a h n; unfold fromSign; rw [diffZero]; exact c.positive _ h n
  total := by
    intro a b ha hb ne
    unfold fromSign
    rw [diffNeg a b]
    exact c.total _ (diffLegal ha hb ne)
  asymm := by
    intro a b _ _ r k
    apply c.asymm _ r
    rw [← diffNeg];exact k
  trans := by
    intro a b d ha hb hd r k
    have ne : a ≠ d := by
      rintro rfl
      apply c.asymm _ r
      rw [← diffNeg];exact k
    unfold fromSign
    rw [← diffTrans a b d]
    exact c.closed _ _ r k (by rw [diffTrans];exact diffLegal ha hd ne)
  common := by
    intro a b d _ _ _ _ _
    simp only [fromSign,diffCommon]
theorem roundTrip {P : V → Prop} (c : Raw P) : Signed (fromSign P) = P := by
  funext x
  apply propext
  constructor
  · rintro ⟨a,b,_,_,r,rfl⟩
    exact r
  · intro h
    obtain ⟨ha,hb,e⟩ := sides (c.domain _ h)
    exact ⟨_,_,ha,hb,by unfold fromSign; rw [e]; exact h,e⟩

theorem exampleRaw : Raw Example7.P := by
  have h := Example7.cone
  refine ⟨h.domain,?_,h.total,h.asymm,h.closed⟩
  intro x hx ne
  refine ⟨by have h' := diffLegal hx emptyEvent ne; rwa [diffZero] at h',?_⟩
  apply (Bool.or_eq_true _ _).mpr
  left
  apply decide_eq_true
  cases x
  simp only [Event,Example7.basis,dot,zero,ne_eq,V.mk.injEq] at hx ne ⊢
  omega
theorem lowerEvents : ∀ k, k < 7 → ¬ EventSuffices k := by
  intro k hk h
  have hh := h _ (compOfRaw exampleRaw)
  rw [weightEquiv (compOfRaw exampleRaw),roundTrip exampleRaw] at hh
  obtain ⟨l,hn,hl,hv,hz⟩ := hh (cancelExcludes Example7.cycleWitness)
  exact Example7.noSix ⟨l,hn,by omega,hv,hz⟩
#print axioms rawOfComparative
#print axioms lowerEvents
end F7
