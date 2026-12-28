import Full
/-! The same result in the wording of Conder and Slinko, section 3: `f(n)` is the least `k`
such that every comparative order satisfying `C_4, ..., C_k` is representable, where `C_m` forbids
exactly `m` distinct comparisons with positive integer multiplicities. The link with `Width`
is that one, two or three comparisons never cancel. -/
namespace F7.Paper
def Small (x : Int) : Prop := x = -1 ∨ x = 0 ∨ x = 1
theorem tri {a b c : Nat} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (∀ x y z : Int, Small x → Small y → Small z → a*x+b*y+c*z = 0 → x+y+z = 0) ∨
    (∀ x y z : Int, Small x → Small y → Small z → a*x+b*y+c*z = 0 → 2*x+y+z = 0) ∨
    (∀ x y z : Int, Small x → Small y → Small z → a*x+b*y+c*z = 0 → 2*y+x+z = 0) ∨
    (∀ x y z : Int, Small x → Small y → Small z → a*x+b*y+c*z = 0 → 2*z+x+y = 0) ∨
    (∀ x y z : Int, Small x → Small y → Small z → a*x+b*y+c*z = 0 → x+y = 0) ∨
    (∀ x y z : Int, Small x → Small y → Small z → a*x+b*y+c*z = 0 → x+z = 0) ∨
    (∀ x y z : Int, Small x → Small y → Small z → a*x+b*y+c*z = 0 → y+z = 0) := by
  have t : (a = b ∧ b = c) ∨ (a = b+c ∧ b = c) ∨ (b = a+c ∧ a = c) ∨ (c = a+b ∧ a = b) ∨
      (c ≠ a+b ∧ b ≠ c ∧ a ≠ c) ∨ (a ≠ b ∧ b ≠ c ∧ a ≠ b+c ∧ b ≠ a+c) ∨
      (a ≠ b ∧ a ≠ c ∧ a ≠ b+c ∧ b ≠ a+c ∧ c ≠ a+b) := by omega
  rcases t with h|h|h|h|h|h|h
  · refine Or.inl ?_
    rintro x y z (rfl|rfl|rfl) (rfl|rfl|rfl) (rfl|rfl|rfl) e <;> omega
  · refine Or.inr (Or.inl ?_)
    rintro x y z (rfl|rfl|rfl) (rfl|rfl|rfl) (rfl|rfl|rfl) e <;> omega
  · refine Or.inr (Or.inr (Or.inl ?_))
    rintro x y z (rfl|rfl|rfl) (rfl|rfl|rfl) (rfl|rfl|rfl) e <;> omega
  · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    rintro x y z (rfl|rfl|rfl) (rfl|rfl|rfl) (rfl|rfl|rfl) e <;> omega
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    rintro x y z (rfl|rfl|rfl) (rfl|rfl|rfl) (rfl|rfl|rfl) e <;> omega
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
    rintro x y z (rfl|rfl|rfl) (rfl|rfl|rfl) (rfl|rfl|rfl) e <;> omega
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))
    rintro x y z (rfl|rfl|rfl) (rfl|rfl|rfl) (rfl|rfl|rfl) e <;> omega
def Tr (x : V) : Prop := Small x.a ∧ Small x.b ∧ Small x.c ∧ Small x.d ∧ Small x.e ∧ Small x.f ∧ Small x.g
theorem small_of {x : V} (h : legal x = true) : Tr x := by
  have h := (Bool.and_eq_true _ _ |>.mp h).1
  simp [trits] at h
  unfold Tr Small
  omega
theorem legal_of {x : V} (h : Tr x) (n : x ≠ zero) : legal x = true := by
  unfold Tr Small at h
  simp only [legal,Bool.and_eq_true,bne_iff_ne]
  refine ⟨?_,n⟩
  simp [trits]; omega
theorem ext {x y : V} (h0 : x.a = y.a) (h1 : x.b = y.b) (h2 : x.c = y.c) (h3 : x.d = y.d)
    (h4 : x.e = y.e) (h5 : x.f = y.f) (h6 : x.g = y.g) : x = y := by
  cases x; cases y; simp_all
variable {P : V → Prop}
theorem no_opp (c : Raw P) {x y : V} (hx : P x) (hy : P y) (h : add x y = zero) : False := by
  apply c.asymm x hx
  have : neg x = y := by
    simp only [add,zero,V.mk.injEq] at h
    apply ext <;> simp only [neg] <;> omega
  rw [this]; exact hy
theorem no_sum (c : Raw P) {x y z : V} (hx : P x) (hy : P y) (hz : P z) (h : add x (add y z) = zero) :
    False := by
  have e : add x y = neg z := by
    simp only [add,zero,V.mk.injEq] at h
    apply ext <;> simp only [neg,add] <;> omega
  have l : legal (add x y) = true := by
    rw [e]
    have s := small_of (c.domain z hz)
    refine legal_of (by unfold Tr Small at *; simp only [neg]; omega) ?_
    intro h0
    have : z = zero := by rw [← dbl z,h0]; rfl
    have hl := c.domain z hz
    rw [this] at hl; simp [legal] at hl
  have := c.closed x y hx hy l
  rw [e] at this
  exact c.asymm z hz this
theorem half {x y z : Int} (hx : Small x) (hy : Small y) (hz : Small z)
    (h : ((2:Nat):Int)*x+(y+z) = 0) : Small (y+x) := by
  unfold Small at *; omega
theorem small_neg {x : Int} (h : Small x) : Small (-x) := by unfold Small at *; omega
theorem no_half (c : Raw P) {x y z : V} (hx : P x) (hy : P y) (hz : P z)
    (h : add (scale 2 x) (add y z) = zero) : False := by
  have sx := small_of (c.domain x hx)
  have sy := small_of (c.domain y hy)
  have sz := small_of (c.domain z hz)
  simp only [add,scale,zero,V.mk.injEq] at h
  by_cases h0 : add y x = zero
  · exact no_opp c hy hx h0
  have e : add z x = neg (add y x) := by apply ext <;> simp only [neg,add] <;> omega
  have t1 : Tr (add y x) := by
    obtain ⟨s0,s1,s2,s3,s4,s5,s6⟩ := sx
    obtain ⟨t0,t1,t2,t3,t4,t5,t6⟩ := sy
    obtain ⟨u0,u1,u2,u3,u4,u5,u6⟩ := sz
    obtain ⟨z0,z1,z2,z3,z4,z5,z6⟩ := h
    exact ⟨half s0 t0 u0 z0,half s1 t1 u1 z1,half s2 t2 u2 z2,half s3 t3 u3 z3,half s4 t4 u4 z4,
      half s5 t5 u5 z5,half s6 t6 u6 z6⟩
  have t2 : Tr (neg (add y x)) := by
    obtain ⟨t0,t1,t2,t3,t4,t5,t6⟩ := t1
    exact ⟨small_neg t0,small_neg t1,small_neg t2,small_neg t3,small_neg t4,small_neg t5,small_neg t6⟩
  have n2 : neg (add y x) ≠ zero := by
    intro q; apply h0; rw [← dbl (add y x),q]; rfl
  have p1 := c.closed y x hy hx (legal_of t1 h0)
  have p2 := c.closed z x hz hx (by rw [e]; exact legal_of t2 n2)
  rw [e] at p2
  exact c.asymm _ p1 p2
theorem noThree (c : Raw P) : ¬ Cancel P 3 := by
  rintro ⟨l,hn,hl,hv,hz⟩
  match l, hn, hl, hv, hz with
  | [], hn, _, _, _ => exact hn rfl
  | [(x,a)], _, _, hv, hz =>
    obtain ⟨hx,ha⟩ := hv (x,a) (by simp)
    have ha : 0 < a := ha
    have s := small_of (c.domain x hx)
    have hl := c.domain x hx
    simp only [combine,add,scale,zero,V.mk.injEq] at hz
    have one (t : Int) (ht : Small t) (e : (a:Int)*t+0 = 0) : t = 0 := by
      rcases ht with rfl|rfl|rfl <;> omega
    obtain ⟨s0,s1,s2,s3,s4,s5,s6⟩ := s
    obtain ⟨z0,z1,z2,z3,z4,z5,z6⟩ := hz
    have : x = zero := ext (one _ s0 z0) (one _ s1 z1) (one _ s2 z2) (one _ s3 z3) (one _ s4 z4)
      (one _ s5 z5) (one _ s6 z6)
    rw [this] at hl; simp [legal] at hl
  | [(x,a),(y,b)], _, _, hv, hz =>
    obtain ⟨hx,ha⟩ := hv (x,a) (by simp)
    obtain ⟨hy,hb⟩ := hv (y,b) (by simp)
    have ha : 0 < a := ha
    have hb : 0 < b := hb
    obtain ⟨s0,s1,s2,s3,s4,s5,s6⟩ := small_of (c.domain x hx)
    obtain ⟨t0,t1,t2,t3,t4,t5,t6⟩ := small_of (c.domain y hy)
    simp only [combine,add,scale,zero,V.mk.injEq] at hz
    have two (s t : Int) (hs : Small s) (ht : Small t) (e : (a:Int)*s+((b:Int)*t+0) = 0) : s+t = 0 := by
      rcases hs with rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl <;> omega
    obtain ⟨z0,z1,z2,z3,z4,z5,z6⟩ := hz
    exact no_opp c hx hy (ext (two _ _ s0 t0 z0) (two _ _ s1 t1 z1) (two _ _ s2 t2 z2) (two _ _ s3 t3 z3)
      (two _ _ s4 t4 z4) (two _ _ s5 t5 z5) (two _ _ s6 t6 z6))
  | [(x,a),(y,b),(z,d)], _, _, hv, hz =>
    obtain ⟨hx,ha⟩ := hv (x,a) (by simp)
    obtain ⟨hy,hb⟩ := hv (y,b) (by simp)
    obtain ⟨hw,hd⟩ := hv (z,d) (by simp)
    obtain ⟨s0,s1,s2,s3,s4,s5,s6⟩ := small_of (c.domain x hx)
    obtain ⟨t0,t1,t2,t3,t4,t5,t6⟩ := small_of (c.domain y hy)
    obtain ⟨u0,u1,u2,u3,u4,u5,u6⟩ := small_of (c.domain z hw)
    simp only [combine,add,scale,zero,V.mk.injEq] at hz
    obtain ⟨z0,z1,z2,z3,z4,z5,z6⟩ := hz
    have as (p q r : Int) (e : (a:Int)*p+((b:Int)*q+((d:Int)*r+0)) = 0) : (a:Int)*p+b*q+d*r = 0 := by omega
    rcases tri (a:=a) (b:=b) (c:=d) ha hb hd with h|h|h|h|h|h|h
    all_goals
      have w0 := h _ _ _ s0 t0 u0 (as _ _ _ z0)
      have w1 := h _ _ _ s1 t1 u1 (as _ _ _ z1)
      have w2 := h _ _ _ s2 t2 u2 (as _ _ _ z2)
      have w3 := h _ _ _ s3 t3 u3 (as _ _ _ z3)
      have w4 := h _ _ _ s4 t4 u4 (as _ _ _ z4)
      have w5 := h _ _ _ s5 t5 u5 (as _ _ _ z5)
      have w6 := h _ _ _ s6 t6 u6 (as _ _ _ z6)
      clear z0 z1 z2 z3 z4 z5 z6 h as
    · refine no_sum c hx hy hw (ext ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> simp only [add,zero] <;> omega
    · refine no_half c hx hy hw (ext ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> simp only [add,scale,zero] <;> omega
    · refine no_half c hy hx hw (ext ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> simp only [add,scale,zero] <;> omega
    · refine no_half c hw hx hy (ext ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> simp only [add,scale,zero] <;> omega
    · refine no_opp c hx hy (ext ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> simp only [add,zero] <;> omega
    · refine no_opp c hx hw (ext ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> simp only [add,zero] <;> omega
    · refine no_opp c hy hw (ext ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> simp only [add,zero] <;> omega
  | _::_::_::_::_, _, hl, _, _ => simp at hl

/-- failure of the paper's `C_m`: exactly `m` distinct comparisons with positive multiplicities -/
def Fails (R : Rel) (m : Nat) : Prop :=
  ∃ l : List Comparison, l.length = m ∧ l ≠ [] ∧ (l.map Prod.fst).Nodup ∧ Allowed R l ∧ balance l = zero
/-- every comparative order satisfying `C_4, ..., C_k` is representable -/
def Bound (k : Nat) : Prop :=
  ∀ R, Comparative R → (∀ m, 4 ≤ m → m ≤ k → ¬ Fails R m) → Weighted R
theorem bound_iff (k : Nat) : Bound k ↔ WidthBound k := by
  constructor
  · intro h R c nw
    apply Classical.byContradiction
    intro nv
    refine nw (h R c fun m _ hm ⟨l,hl,hn,nd,ha,hz⟩ => nv ⟨l,hn,by omega,nd,ha,hz⟩)
  · intro h R c hm
    apply Classical.byContradiction
    intro nw
    obtain ⟨l,hn,hl,nd,ha,hz⟩ := h R c nw
    by_cases h4 : 4 ≤ l.length
    · exact hm _ h4 hl ⟨l,rfl,hn,nd,ha,hz⟩
    · exact noThree (rawOfComparative c) ((violationIff R 3).mp ⟨l,hn,by omega,nd,ha,hz⟩)
/-- `f(7) = 7` with the definition of `f` used in the paper -/
theorem f_seven : Bound 7 ∧ ∀ k, k < 7 → ¬ Bound k :=
  ⟨(bound_iff 7).mpr seven.1, fun k hk h => seven.2 k hk ((bound_iff k).mp h)⟩
#print axioms noThree
#print axioms f_seven
end F7.Paper
