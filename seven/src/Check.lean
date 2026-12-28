import Weak
/-! Kernel-friendly checker. A state is a natural number whose bit `10*c` records
that the ternary direction with code `c` is known to be positive. All bulk work is
done by bignum operations that the kernel evaluates natively. -/
namespace F7.Star
set_option maxRecDepth 4000

def lanes (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2^(10*n) * f n + lanes f n
theorem lanes_lt {f : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i < 1024) : lanes f n < 2^(10*n) := by
  induction n with
  | zero => simp [lanes]
  | succ n ih =>
    have a := ih (fun i hi => h i (by omega))
    have b := h n (by omega)
    have e : 2^(10*(n+1)) = 2^(10*n) * 1024 := by rw [show 10*(n+1) = 10*n+10 by omega, Nat.pow_add]
    have c : 2^(10*n) * (f n + 1) ≤ 2^(10*n) * 1024 := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add] at c
    simp only [lanes]; omega
theorem testBit_lanes {f : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i < 1024) (i j : Nat) (hj : j < 10) :
    (lanes f n).testBit (10*i+j) = (decide (i < n) && (f i).testBit j) := by
  induction n with
  | zero => simp [lanes]
  | succ n ih =>
    have a := lanes_lt (f:=f) (n:=n) (fun i hi => h i (by omega))
    simp only [lanes]
    rw [Nat.testBit_two_pow_mul_add _ a]
    by_cases h1 : i < n
    · rw [ite_eq_left (by omega), ih (fun i hi => h i (by omega))]
      simp [h1, show i < n+1 by omega]
    · rw [ite_eq_right (by omega)]
      by_cases h2 : i = n
      · subst h2; simp
      · have hb : f n < 2^10 := h n (by omega)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))]
        simp [show ¬ i < n+1 by omega]
theorem lanes_add (f g : Nat → Nat) (n : Nat) : lanes f n + lanes g n = lanes (fun i => f i + g i) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [lanes, ← ih, Nat.mul_add]; omega
theorem lanes_mul (p : Nat) (f : Nat → Nat) (n : Nat) : p * lanes f n = lanes (fun i => p * f i) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [lanes, ← ih, Nat.mul_add, Nat.mul_left_comm]

attribute [irreducible] lanes
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
def dg (k i : Nat) : Nat := i / 3^k % 3
def lo (k i : Nat) : Nat := bif Nat.ble (dg k i) 1 then 1 else 0
def hi (k i : Nat) : Nat := bif Nat.ble 1 (dg k i) then 1 else 0
def ones : Nat := lanes (fun _ => 1) 2187

/-- mask of the codes that can be added to `x` -/
def maskAt (k x : Nat) : Nat :=
  bif Nat.beq (dg k x) 1 then ones else bif Nat.beq (dg k x) 2 then lanes (lo k) 2187 else lanes (hi k) 2187
def maskOf (x : Nat) : Nat :=
  maskAt 0 x &&& (maskAt 1 x &&& (maskAt 2 x &&& (maskAt 3 x &&& (maskAt 4 x &&& (maskAt 5 x &&& maskAt 6 x)))))
theorem bit_ones {i : Nat} (h : ones.testBit (10*i) = true) : i < 2187 := by
  have := testBit_lanes (f:=fun _ => 1) (n:=2187) (by intros; omega) i 0 (by omega)
  rw [Nat.add_zero] at this
  rw [ones, this] at h
  simp at h; exact h
theorem bit_ones' {i : Nat} (h : i < 2187) : ones.testBit (10*i) = true := by
  have := testBit_lanes (f:=fun _ => 1) (n:=2187) (by intros; omega) i 0 (by omega)
  rw [Nat.add_zero] at this
  rw [ones, this]; simp [h]
theorem dg_lt (k i : Nat) : dg k i < 3 := Nat.mod_lt _ (by omega)
theorem maskAt_one {k x : Nat} (h : dg k x = 1) : maskAt k x = ones := by
  unfold maskAt; rw [h]; exact cond_true _ _
theorem maskAt_two {k x : Nat} (h : dg k x = 2) : maskAt k x = lanes (lo k) 2187 := by
  unfold maskAt; rw [h]; exact (cond_false _ _).trans (cond_true _ _)
theorem maskAt_zero {k x : Nat} (h : dg k x = 0) : maskAt k x = lanes (hi k) 2187 := by
  unfold maskAt; rw [h]; exact (cond_false _ _).trans (cond_false _ _)
theorem lo_le (k i : Nat) : lo k i ≤ 1 := by unfold lo; cases Nat.ble (dg k i) 1 <;> simp
theorem hi_le (k i : Nat) : hi k i ≤ 1 := by unfold hi; cases Nat.ble 1 (dg k i) <;> simp
theorem lo_spec {k i : Nat} (h : (lo k i).testBit 0 = true) : dg k i ≤ 1 := by
  apply Classical.byContradiction; intro hc
  have e : Nat.ble (dg k i) 1 = false := by
    cases hh : Nat.ble (dg k i) 1
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true hh) hc
  simp [lo, e] at h
theorem hi_spec {k i : Nat} (h : (hi k i).testBit 0 = true) : 1 ≤ dg k i := by
  apply Classical.byContradiction; intro hc
  have e : Nat.ble 1 (dg k i) = false := by
    cases hh : Nat.ble 1 (dg k i)
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true hh) hc
  simp [hi, e] at h
theorem bit_lanes {f : Nat → Nat} (hf : ∀ i, f i ≤ 1) {i : Nat}
    (h : (lanes f 2187).testBit (10*i) = true) : i < 2187 ∧ (f i).testBit 0 = true := by
  have t := testBit_lanes (f:=f) (n:=2187) (fun i _ => by have := hf i; omega) i 0 (by omega)
  rw [Nat.add_zero] at t
  rw [t, Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1,h.2⟩
theorem bit_maskAt {k x i : Nat} (h : (maskAt k x).testBit (10*i) = true) :
    i < 2187 ∧ ∃ u, u < 3 ∧ dg k i + dg k x = u + 1 := by
  have hx := dg_lt k x
  have hi' := dg_lt k i
  have : dg k x = 1 ∨ dg k x = 2 ∨ dg k x = 0 := by omega
  rcases this with e|e|e
  · rw [maskAt_one e] at h
    exact ⟨bit_ones h,dg k i,by omega,by omega⟩
  · rw [maskAt_two e] at h
    have ⟨h1,h2⟩ := bit_lanes (lo_le k) h
    have := lo_spec h2
    exact ⟨h1,dg k i + 1,by omega,by omega⟩
  · rw [maskAt_zero e] at h
    have ⟨h1,h2⟩ := bit_lanes (hi_le k) h
    have := hi_spec h2
    exact ⟨h1,dg k i - 1,by omega,by omega⟩
theorem code_expand {i : Nat} (h : i < 2187) :
    i = dg 0 i + 3*dg 1 i + 9*dg 2 i + 27*dg 3 i + 81*dg 4 i + 243*dg 5 i + 729*dg 6 i := by
  simp only [dg]; omega
theorem dg_of {i a b c d e f g : Nat} (h : i = a+3*b+9*c+27*d+81*e+243*f+729*g)
    (ha : a < 3) (hb : b < 3) (hc : c < 3) (hd : d < 3) (he : e < 3) (hf : f < 3) (hg : g < 3) :
    dg 0 i = a ∧ dg 1 i = b ∧ dg 2 i = c ∧ dg 3 i = d ∧ dg 4 i = e ∧ dg 5 i = f ∧ dg 6 i = g := by
  simp only [dg]; omega
theorem tern_dg (c : Nat) : tern c = ⟨(dg 0 c:Int)-1,(dg 1 c:Int)-1,(dg 2 c:Int)-1,(dg 3 c:Int)-1,
    (dg 4 c:Int)-1,(dg 5 c:Int)-1,(dg 6 c:Int)-1⟩ := by
  simp [tern,digit,dg]
theorem maskSound {x i e : Nat} (hx : x < 2187) (h : (maskOf x).testBit (10*i) = true)
    (he : i + x = 1093 + e) : i < 2187 ∧ e < 2187 ∧ tern e = add (tern i) (tern x) := by
  simp only [maskOf, Nat.testBit_and, Bool.and_eq_true] at h
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := h
  obtain ⟨hi,u0,h0,e0⟩ := bit_maskAt h0
  obtain ⟨_,u1,h1,e1⟩ := bit_maskAt h1
  obtain ⟨_,u2,h2,e2⟩ := bit_maskAt h2
  obtain ⟨_,u3,h3,e3⟩ := bit_maskAt h3
  obtain ⟨_,u4,h4,e4⟩ := bit_maskAt h4
  obtain ⟨_,u5,h5,e5⟩ := bit_maskAt h5
  obtain ⟨_,u6,h6,e6⟩ := bit_maskAt h6
  have ei := code_expand hi
  have ex := code_expand hx
  have ee : e = u0+3*u1+9*u2+27*u3+81*u4+243*u5+729*u6 := by omega
  obtain ⟨d0,d1,d2,d3,d4,d5,d6⟩ := dg_of ee h0 h1 h2 h3 h4 h5 h6
  refine ⟨hi,by omega,?_⟩
  simp only [tern_dg, add, V.mk.injEq, d0, d1, d2, d3, d4, d5, d6]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

/-- digits spread in radix 1024 (Horner form) -/
def wide (x : Nat) : Nat :=
  dg 0 x + 1024*(dg 1 x + 1024*(dg 2 x + 1024*(dg 3 x + 1024*(dg 4 x + 1024*(dg 5 x + 1024*dg 6 x)))))
def unit : Nat := 1+1024*(1+1024*(1+1024*(1+1024*(1+1024*(1+1024*1)))))
def elOK (x pos m w : Nat) : Bool :=
  Nat.blt x 2187 && (!Nat.beq x 1093 && (Nat.beq pos (10*x) && (Nat.beq m (maskOf x) && Nat.beq w (wide x))))
/-- one of the 2186 directions with its precomputed data -/
structure El where
  x : Nat
  pos : Nat
  m : Nat
  w : Nat
  ok : elOK x pos m w = true
theorem El.spec (e : El) : e.x < 2187 ∧ e.x ≠ 1093 ∧ e.pos = 10*e.x ∧ e.m = maskOf e.x ∧ e.w = wide e.x := by
  have h := e.ok
  simp only [elOK, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at h
  refine ⟨h.1,?_,Nat.eq_of_beq_eq_true h.2.2.1,Nat.eq_of_beq_eq_true h.2.2.2.1,Nat.eq_of_beq_eq_true h.2.2.2.2⟩
  exact Nat.ne_of_beq_eq_false h.2.1

inductive TL where
  | nil
  | cons (e : El) (c : Nat) (l : TL)
noncomputable def memb (S : Nat) (l : TL) : Nat :=
  TL.rec (motive := fun _ => Nat) 1 (fun e _ _ ih => Nat.land (Nat.shiftRight S e.pos) ih) l
noncomputable def sumW (l : TL) : Nat :=
  TL.rec (motive := fun _ => Nat) 0 (fun e c _ ih => Nat.add (Nat.mul c e.w) ih) l
noncomputable def sumC (l : TL) : Nat :=
  TL.rec (motive := fun _ => Nat) 0 (fun _ c _ ih => Nat.add c ih) l
noncomputable def len (l : TL) : Nat :=
  TL.rec (motive := fun _ => Nat) 0 (fun _ _ _ ih => Nat.succ ih) l

noncomputable def force (n : Nat) (f : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) n
theorem force_eq (n : Nat) (f : Nat → Bool) : force n f = f n := by cases n <;> rfl

def L0 : Nat := lanes (dg 0) 2187
def L1 : Nat := lanes (dg 1) 2187
def L2 : Nat := lanes (dg 2) 2187
def L3 : Nat := lanes (dg 3) 2187
def L4 : Nat := lanes (dg 4) 2187
def L5 : Nat := lanes (dg 5) 2187
def L6 : Nat := lanes (dg 6) 2187
/-- constants used by the checker, passed as one record so that they can be literals -/
structure Con where
  l0 : Nat
  l1 : Nat
  l2 : Nat
  l3 : Nat
  l4 : Nat
  l5 : Nat
  l6 : Nat
  o : Nat
  ok : l0 = L0 ∧ l1 = L1 ∧ l2 = L2 ∧ l3 = L3 ∧ l4 = L4 ∧ l5 = L5 ∧ l6 = L6 ∧ o = ones

def tot (p0 p1 p2 p3 p4 p5 p6 : Nat) : Nat :=
  Nat.add p0 (Nat.add p1 (Nat.add p2 (Nat.add p3 (Nat.add p4 (Nat.add p5 p6)))))
def gset (C : Con) (p0 p1 p2 p3 p4 p5 p6 : Nat) : Nat :=
  Nat.land (Nat.shiftRight
    (Nat.add (Nat.mul p0 C.l0) (Nat.add (Nat.mul p1 C.l1) (Nat.add (Nat.mul p2 C.l2)
      (Nat.add (Nat.mul p3 C.l3) (Nat.add (Nat.mul p4 C.l4) (Nat.add (Nat.mul p5 C.l5)
      (Nat.add (Nat.mul p6 C.l6) (Nat.mul (Nat.sub 511 (tot p0 p1 p2 p3 p4 p5 p6)) C.o)))))))) 9) C.o
noncomputable def starOK (C : Con) (p0 p1 p2 p3 p4 p5 p6 S : Nat) : Bool :=
  and (Nat.ble 1 p0) (and (Nat.ble (tot p0 p1 p2 p3 p4 p5 p6) 511)
    (force (gset C p0 p1 p2 p3 p4 p5 p6) fun g => Nat.beq (Nat.land g S) g))
def stepV (e : El) (S : Nat) : Nat :=
  Nat.lor S (Nat.mul (Nat.shiftRight (Nat.shiftLeft (Nat.land S e.m) e.pos) 10930)
    (Nat.land (Nat.shiftRight S e.pos) 1))
def setb (pos S : Nat) : Nat := Nat.lor S (Nat.shiftLeft 1 pos)
noncomputable def coneOK (e : El) (d : Nat) (l : TL) (S : Nat) : Bool :=
  and (Nat.ble 1 d) (and (Nat.beq (memb S l) 1) (and (Nat.ble (len l) 6)
    (force (sumC l) fun c => and (Nat.ble (Nat.add (Nat.mul 2 c) (Nat.mul 2 d)) 1023)
      (Nat.beq (Nat.add (sumW l) (Nat.mul d unit)) (Nat.add (Nat.mul d e.w) (Nat.mul c unit))))))

inductive T where
  | star (p0 p1 p2 p3 p4 p5 p6 : Nat)
  | fork (e : El) (l r : T)
  | step (e : El) (t : T)
  | cone (e : El) (d : Nat) (l : TL) (t : T)
  | hole (s : Nat)
noncomputable def check (C : Con) (b : Bool) (t : T) : Nat → Bool :=
  T.rec (motive := fun _ => Nat → Bool)
    (fun p0 p1 p2 p3 p4 p5 p6 S => starOK C p0 p1 p2 p3 p4 p5 p6 S)
    (fun e _ _ hl hr S => and (force (setb e.pos S) hl) (force (setb (Nat.sub 21860 e.pos) S) hr))
    (fun e _ h S => force (stepV e S) h)
    (fun e d l _ h S => and (coneOK e d l S) (force (setb e.pos S) h))
    (fun s S => and b (Nat.beq (Nat.land s S) s)) t

def Inv (P : V → Prop) (S : Nat) : Prop :=
  ∀ c, c < 2187 → S.testBit (10*c) = true → c ≠ 1093 ∧ P (tern c)
def Cov (S : Nat) : Prop := ∀ P, Cone P → ¬ Represents P → ¬ Cancel P 7 → Inv P S → False
def pending (t : T) : Prop :=
  T.rec (motive := fun _ => Prop) (fun _ _ _ _ _ _ _ => True) (fun _ _ _ hl hr => hl ∧ hr)
    (fun _ _ h => h) (fun _ _ _ _ h => h) (fun s => Cov s) t

variable {P : V → Prop} {S : Nat}
theorem inv_set {pos x : Nat} (hx : x ≠ 1093) (hp : pos = 10*x) (h : Inv P S) (u : P (tern x)) :
    Inv P (setb pos S) := by
  intro c hc hb
  change (S ||| 1 <<< pos).testBit (10*c) = true at hb
  rw [Nat.testBit_or, Bool.or_eq_true] at hb
  rcases hb with hb|hb
  · exact h c hc hb
  · rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at hb
    have : pos = 10*c := by simpa using hb
    have : x = c := by omega
    subst this
    exact ⟨hx,u⟩
theorem bit_and_one {S pos : Nat} (h : (Nat.land (Nat.shiftRight S pos) 1) ≠ 0) : S.testBit pos = true := by
  change (S >>> pos) &&& 1 ≠ 0 at h
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow] at h
  rw [Nat.testBit_eq_decide_div_mod_eq]
  simp; omega
theorem inv_step (cp : Cone P) (e : El) (h : Inv P S) : Inv P (stepV e S) := by
  obtain ⟨hx,hn,hp,hm,_⟩ := e.spec
  intro c hc hb
  change (S ||| ((S &&& e.m) <<< e.pos) >>> 10930 * ((S >>> e.pos) &&& 1)).testBit (10*c) = true at hb
  rw [Nat.testBit_or, Bool.or_eq_true] at hb
  rcases hb with hb|hb
  · exact h c hc hb
  by_cases hz : (S >>> e.pos) &&& 1 = 0
  · rw [hz] at hb; simp at hb
  have hxP := h e.x hx (by rw [← hp]; exact bit_and_one hz)
  have one : (S >>> e.pos) &&& 1 = 1 := by
    have : (S >>> e.pos) &&& 1 < 2 := by rw [Nat.and_one_is_mod]; omega
    omega
  rw [one, Nat.mul_one, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Bool.and_eq_true, hp, hm] at hb
  have hge : 10*e.x ≤ 10930+10*c := by simpa using hb.1
  have hb := hb.2
  rw [show 10930+10*c-10*e.x = 10*(1093+c-e.x) by omega, Nat.testBit_and, Bool.and_eq_true] at hb
  obtain ⟨hi,_,ht⟩ := maskSound (e:=c) hx hb.2 (by omega)
  have hiP := h _ hi hb.1
  by_cases hc0 : c = 1093
  · exfalso
    subst hc0
    rw [ternMid] at ht
    have : tern (1093+1093-e.x) = neg (tern e.x) := by rw [neg_tern (by omega)]
    rw [this] at hiP
    exact cp.asymm _ hxP.2 hiP.2
  · refine ⟨hc0,?_⟩
    rw [ht]
    exact cp.closed _ _ hiP.2 hxP.2 (by rw [← ht]; exact legal_tern hc hc0)

def terms : TL → List Term
  | .nil => []
  | .cons e c l => (tern e.x,c) :: terms l
theorem memb_spec (S : Nat) (l : TL) : memb S l ≤ 1 := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons e c l ih => exact Nat.le_trans (Nat.and_le_right (n:=S >>> e.pos) (m:=memb S l)) ih
theorem terms_pos (h : Inv P S) (l : TL) (hm : memb S l = 1) : ∀ t ∈ terms l, P t.1 := by
  induction l with
  | nil => simp [terms]
  | cons e c l ih =>
    have hm : (S >>> e.pos) &&& memb S l = 1 := hm
    have h1 := memb_spec S l
    have h2 : memb S l = 1 := by
      have := Nat.and_le_right (n:=S >>> e.pos) (m:=memb S l); omega
    rw [h2] at hm
    obtain ⟨hx,_,hp,_⟩ := e.spec
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact (h e.x hx (by rw [← hp]; exact bit_and_one (by change (S >>> e.pos) &&& 1 ≠ 0; omega))).2
    · exact ih h2 t ht
theorem terms_len (l : TL) : (terms l).length = len l := by
  induction l with
  | nil => rfl
  | cons e c l ih => change _ = Nat.succ (len l); simp [terms, ih]
def Sum7 (l : TL) (k : Nat) : Nat := match l with
  | .nil => 0
  | .cons e c l => c * dg k e.x + Sum7 l k
theorem sum7_le (l : TL) (k : Nat) : Sum7 l k ≤ 2 * sumC l := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons e c l ih =>
    change _ ≤ 2 * (c + sumC l)
    have : c * dg k e.x ≤ c * 2 := Nat.mul_le_mul_left _ (by have := dg_lt k e.x; omega)
    simp only [Sum7]; omega
theorem sumW_eq (l : TL) : sumW l = Sum7 l 0 + 1024*(Sum7 l 1 + 1024*(Sum7 l 2 + 1024*(Sum7 l 3 +
    1024*(Sum7 l 4 + 1024*(Sum7 l 5 + 1024*Sum7 l 6))))) := by
  induction l with
  | nil => rfl
  | cons e c l ih =>
    change c * e.w + sumW l = _
    rw [e.spec.2.2.2.2, ih]
    simp only [Sum7, wide]; grind
theorem combine_terms (l : TL) : combine (terms l) =
    ⟨(Sum7 l 0:Int)-sumC l,(Sum7 l 1:Int)-sumC l,(Sum7 l 2:Int)-sumC l,(Sum7 l 3:Int)-sumC l,
     (Sum7 l 4:Int)-sumC l,(Sum7 l 5:Int)-sumC l,(Sum7 l 6:Int)-sumC l⟩ := by
  induction l with
  | nil => rfl
  | cons e c l ih =>
    have hs : sumC (.cons e c l) = c + sumC l := rfl
    simp only [terms, combine, ih, hs, tern_dg, Sum7, scale, add, V.mk.injEq, Int.natCast_add, Int.natCast_mul]
    grind
theorem combine_filter (l : List Term) : combine (l.filter fun t => decide (0 < t.2)) = combine l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨x,c⟩ := t
    by_cases h : 0 < c
    · simp [h, combine, ih]
    · have : c = 0 := by omega
      subst this
      simp [combine, ih, add, scale]
theorem digits_eq {a b : Nat} {A B : Nat} (h : a + 1024*A = b + 1024*B) (ha : a < 1024) (hb : b < 1024) :
    a = b ∧ A = B := by omega
theorem inv_cone (cp : Cone P) (nc : ¬ Cancel P 7) (e : El) (d : Nat) (l : TL) (h : Inv P S)
    (hc : coneOK e d l S = true) : P (tern e.x) := by
  simp only [coneOK, force_eq, Bool.and_eq_true] at hc
  obtain ⟨hd,hm,hl,hs,he⟩ := hc
  have hd := Nat.le_of_ble_eq_true hd
  have hl := Nat.le_of_ble_eq_true hl
  have hs : 2 * sumC l + 2 * d ≤ 1023 := Nat.le_of_ble_eq_true hs
  have he : sumW l + d * unit = d * e.w + sumC l * unit := Nat.eq_of_beq_eq_true he
  have hm := Nat.eq_of_beq_eq_true hm
  obtain ⟨hx,hn,_,_,hw⟩ := e.spec
  rcases cp.total _ (legal_tern hx hn) with hp|hp
  · exact hp
  exfalso
  apply nc
  have b (k : Nat) := sum7_le l k
  have g (k : Nat) : d * dg k e.x ≤ d * 2 := Nat.mul_le_mul_left _ (by have := dg_lt k e.x; omega)
  have key : (Sum7 l 0 + d) + 1024*((Sum7 l 1 + d) + 1024*((Sum7 l 2 + d) + 1024*((Sum7 l 3 + d) +
      1024*((Sum7 l 4 + d) + 1024*((Sum7 l 5 + d) + 1024*(Sum7 l 6 + d)))))) =
      (d * dg 0 e.x + sumC l) + 1024*((d * dg 1 e.x + sumC l) + 1024*((d * dg 2 e.x + sumC l) +
      1024*((d * dg 3 e.x + sumC l) + 1024*((d * dg 4 e.x + sumC l) + 1024*((d * dg 5 e.x + sumC l) +
      1024*(d * dg 6 e.x + sumC l)))))) := by
    rw [sumW_eq, hw] at he
    simp only [wide, unit] at he
    grind
  have b0 := b 0
  have b1 := b 1
  have b2 := b 2
  have b3 := b 3
  have b4 := b 4
  have b5 := b 5
  have b6 := b 6
  have g0 := g 0
  have g1 := g 1
  have g2 := g 2
  have g3 := g 3
  have g4 := g 4
  have g5 := g 5
  have g6 := g 6
  obtain ⟨k0,key⟩ := digits_eq key (by omega) (by omega)
  obtain ⟨k1,key⟩ := digits_eq key (by omega) (by omega)
  obtain ⟨k2,key⟩ := digits_eq key (by omega) (by omega)
  obtain ⟨k3,key⟩ := digits_eq key (by omega) (by omega)
  obtain ⟨k4,key⟩ := digits_eq key (by omega) (by omega)
  obtain ⟨k5,k6⟩ := digits_eq key (by omega) (by omega)
  have ll := terms_len l
  refine ⟨(neg (tern e.x),d) :: (terms l).filter fun t => decide (0 < t.2), by simp, ?_, ?_, ?_⟩
  · have := List.length_filter_le (fun t : Term => decide (0 < t.2)) (terms l)
    simp only [List.length_cons]; omega
  · intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact ⟨hp,by change 0 < d; omega⟩
    · have := List.mem_filter.mp ht
      exact ⟨terms_pos h l hm t this.1,of_decide_eq_true this.2⟩
  · simp only [combine, combine_filter, combine_terms, tern_dg, neg, scale, add, zero, V.mk.injEq]
    have c0 := congrArg (Nat.cast (R:=Int)) k0
    have c1 := congrArg (Nat.cast (R:=Int)) k1
    have c2 := congrArg (Nat.cast (R:=Int)) k2
    have c3 := congrArg (Nat.cast (R:=Int)) k3
    have c4 := congrArg (Nat.cast (R:=Int)) k4
    have c5 := congrArg (Nat.cast (R:=Int)) k5
    have c6 := congrArg (Nat.cast (R:=Int)) k6
    simp only [Int.natCast_add, Int.natCast_mul] at c0 c1 c2 c3 c4 c5 c6
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> grind

theorem gset_eq (C : Con) (p0 p1 p2 p3 p4 p5 p6 : Nat) : gset C p0 p1 p2 p3 p4 p5 p6 =
    ((lanes (fun i => p0 * dg 0 i + (p1 * dg 1 i + (p2 * dg 2 i + (p3 * dg 3 i + (p4 * dg 4 i +
      (p5 * dg 5 i + (p6 * dg 6 i + (511 - tot p0 p1 p2 p3 p4 p5 p6) * 1))))))) 2187) >>> 9) &&& ones := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,ho⟩ := C.ok
  simp only [← lanes_add, ← lanes_mul]
  change (_ >>> 9) &&& C.o = _
  rw [h0,h1,h2,h3,h4,h5,h6,ho]
  rfl
theorem no_star (cp : Cone P) (nr : ¬ Represents P) (nc : ¬ Cancel P 7) (C : Con)
    {p0 p1 p2 p3 p4 p5 p6 : Nat} (h : Inv P S) (hs : starOK C p0 p1 p2 p3 p4 p5 p6 S = true) : False := by
  simp only [starOK, force_eq, Bool.and_eq_true] at hs
  obtain ⟨h0,ht,hg⟩ := hs
  have h0 := Nat.le_of_ble_eq_true h0
  have ht := Nat.le_of_ble_eq_true ht
  have hg : gset C p0 p1 p2 p3 p4 p5 p6 &&& S = gset C p0 p1 p2 p3 p4 p5 p6 := Nat.eq_of_beq_eq_true hg
  have tt : tot p0 p1 p2 p3 p4 p5 p6 = p0+(p1+(p2+(p3+(p4+(p5+p6))))) := rfl
  apply nr
  let p : V := ⟨p0,p1,p2,p3,p4,p5,p6⟩
  refine weak cp nc p ⟨0,by simp,?_⟩ ?_
  · change (p0:Int) ≠ 0; omega
  intro z hz
  apply Classical.byContradiction
  intro hneg
  obtain ⟨he,hx⟩ := encoded z (Bool.and_eq_true _ _ |>.mp (cp.domain z hz)).1
  generalize enc z = c at he hx
  subst hx
  have nn : neg (tern c) = tern (2186-c) := neg_tern he
  have hd : 0 < dot p (tern (2186-c)) := by rw [← nn, posdot_neg]; omega
  generalize hce : 2186 - c = c' at nn hd
  have hc' : c' < 2187 := by omega
  have m (k q : Nat) : q * dg k c' ≤ q * 2 := Nat.mul_le_mul_left _ (by have := dg_lt k c'; omega)
  have big : tot p0 p1 p2 p3 p4 p5 p6 < p0 * dg 0 c' + (p1 * dg 1 c' + (p2 * dg 2 c' + (p3 * dg 3 c' +
      (p4 * dg 4 c' + (p5 * dg 5 c' + p6 * dg 6 c'))))) := by
    rw [tern_dg] at hd
    simp only [dot, p, Int.mul_sub, Int.mul_one, ← Int.natCast_mul] at hd
    omega
  have bit : S.testBit (10*c') = true := by
    have : (gset C p0 p1 p2 p3 p4 p5 p6).testBit (10*c') = true := by
      rw [gset_eq, Nat.testBit_and, bit_ones' hc', Nat.testBit_shiftRight, Nat.add_comm 9,
        testBit_lanes _ _ _ (by omega)]
      · simp only [hc', decide_true, Bool.true_and, Bool.and_true, Nat.testBit_eq_decide_div_mod_eq,
          decide_eq_true_eq]
        have m0 := m 0 p0
        have m1 := m 1 p1
        have m2 := m 2 p2
        have m3 := m 3 p3
        have m4 := m 4 p4
        have m5 := m 5 p5
        have m6 := m 6 p6
        omega
      · intro i _
        have m (k q : Nat) : q * dg k i ≤ q * 2 := Nat.mul_le_mul_left _ (by have := dg_lt k i; omega)
        have m0 := m 0 p0
        have m1 := m 1 p1
        have m2 := m 2 p2
        have m3 := m 3 p3
        have m4 := m 4 p4
        have m5 := m 5 p5
        have m6 := m 6 p6
        omega
    rw [← hg, Nat.testBit_and, Bool.and_eq_true] at this
    exact this.2
  have := (h c' hc' bit).2
  rw [← nn] at this
  exact cp.asymm _ hz this

theorem sound (C : Con) (b : Bool) (t : T) : ∀ S, check C b t S = true → (b = true → pending t) → Cov S := by
  induction t with
  | star p0 p1 p2 p3 p4 p5 p6 =>
    intro S hc _ P cp nr nc h
    exact no_star cp nr nc C h hc
  | fork e l r hl hr =>
    intro S hc hp P cp nr nc h
    change and (force (setb e.pos S) (check C b l)) (force (setb (Nat.sub 21860 e.pos) S) (check C b r)) = true at hc
    rw [force_eq, force_eq, Bool.and_eq_true] at hc
    obtain ⟨hx,hn,hq,_⟩ := e.spec
    rcases cp.total _ (legal_tern hx hn) with u|u
    · exact hl _ hc.1 (fun q => (hp q).1) P cp nr nc (inv_set hn hq h u)
    · rw [neg_tern (by omega)] at u
      refine hr _ hc.2 (fun q => (hp q).2) P cp nr nc (inv_set (x:=2186-e.x) (by omega) ?_ h u)
      change 21860 - e.pos = _
      omega
  | step e t ih =>
    intro S hc hp P cp nr nc h
    change force (stepV e S) (check C b t) = true at hc
    rw [force_eq] at hc
    exact ih _ hc hp P cp nr nc (inv_step cp e h)
  | cone e d l t ih =>
    intro S hc hp P cp nr nc h
    change and (coneOK e d l S) (force (setb e.pos S) (check C b t)) = true at hc
    rw [force_eq, Bool.and_eq_true] at hc
    exact ih _ hc.2 hp P cp nr nc (inv_set e.spec.2.1 e.spec.2.2.1 h (inv_cone cp nc e d l h hc.1))
  | hole s =>
    intro S hc hp P cp nr nc h
    have ⟨hb,hc⟩ : b = true ∧ Nat.beq (Nat.land s S) s = true := Bool.and_eq_true _ _ |>.mp hc
    have hc : s &&& S = s := Nat.eq_of_beq_eq_true hc
    refine hp hb P cp nr nc fun c hc' hb => h c hc' ?_
    rw [← hc, Nat.testBit_and, Bool.and_eq_true] at hb
    exact hb.2
/-- ternary code of the direction with index `i` in `vec` -/
def cd (i : Nat) : Nat := if i < 1093 then 1094+i else 2185-i
theorem tern_cd {i : Nat} (h : i < 2186) : tern (cd i) = vec i := by
  rw [vec_eq h]
  unfold cd dir
  by_cases h1 : i < 1093
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1, neg_tern (by omega), show 2186-(1+i) = 2185-i by omega]
/-- the thirteen standing directions `init`, as a state -/
def S0 : Nat := init.foldr (fun i s => setb (10*cd i) s) 0
theorem inv_ids {P : V → Prop} (l : List Nat) (hl : ∀ i ∈ l, i < 2186) (h : ∀ i ∈ l, P (vec i)) :
    Inv P (l.foldr (fun i s => setb (10*cd i) s) 0) := by
  induction l with
  | nil => intro c _ hb; simp at hb
  | cons i l ih =>
    refine inv_set (x:=cd i) ?_ rfl (ih (fun j hj => hl j (by simp [hj])) (fun j hj => h j (by simp [hj]))) ?_
    · have := hl i (by simp); unfold cd; split <;> omega
    · rw [tern_cd (hl i (by simp))]; exact h i (by simp)
theorem cover_of (h : Cov S0) : Cover init := by
  intro P cp u nr
  apply Classical.byContradiction
  intro nc
  exact h P cp nr nc (inv_ids init (by decide) (fun i hi => u _ (List.mem_map.mpr ⟨i,hi,rfl⟩)))
#print axioms sound
#print axioms cover_of
end F7.Star
