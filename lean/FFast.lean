import FCheck
/-! The same pruned test on packed natural numbers (one bignum addition per node), for the kernel.
Digits `t = w+1 ∈ {0,1,2}`; lane `i` of the packed state is `Σ t_k C_k[i]`; the centre is `Σ C_k[i]`. -/
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PFN
/-- packed value of a list of lanes in base `B` -/
def pk (B : Nat) : List Nat → Nat
  | [] => 0
  | a::as => a + B * pk B as
/-- every lane of `s` exceeds the entry of `T` -/
def gtP (B : Nat) : List Nat → Nat → Bool
  | [], _ => true
  | t::ts, s => Nat.blt t (s % B) && gtP B ts (s / B)
def ltP (B : Nat) : List Nat → Nat → Bool
  | [], _ => true
  | t::ts, s => Nat.blt (s % B) t && ltP B ts (s / B)
/-- ternary code of a digit list, most significant digit first -/
def leafP (B : Nat) (T : List Nat) (K : List Nat) (s c : Nat) : Bool :=
  gtP B T s || (ltP B T s || K.any fun k => Nat.beq k c)
def chkP (B : Nat) (T K : List Nat) : List Nat → List Nat → Nat → Nat → Bool
  | [], _, s, c => leafP B T K s c
  | p::ps, r::rs, s, c => gtP B T s || (ltP B T (s + r) ||
      (chkP B T K ps rs (s+p) (3*c+1) && (chkP B T K ps rs (s+2*p) (3*c+2) && chkP B T K ps rs s (3*c))))
  | _::_, [], _, _ => false
theorem gtP_ok {B : Nat} (hB : 0 < B) : ∀ (T s : List Nat), s.length = T.length → (∀ a ∈ s, a < B) →
    gtP B T (pk B s) = true → ∀ i (h1 : i < T.length) (h2 : i < s.length), T[i] < s[i]
  | t::T, a::s, h, hb, g, i, h1, h2 => by
    have ha := hb a (by simp)
    simp only [gtP,pk,Bool.and_eq_true] at g
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.add_mul_div_left _ _ hB,Nat.div_eq_of_lt ha,Nat.zero_add] at g
    cases i with
    | zero => simpa [Nat.blt_eq] using g.1
    | succ i => simpa using gtP_ok hB T s (by simpa using h) (fun b hb' => hb b (by simp [hb'])) g.2 i (by simpa using h1) (by simpa using h2)
theorem ltP_ok {B : Nat} (hB : 0 < B) : ∀ (T s : List Nat), s.length = T.length → (∀ a ∈ s, a < B) →
    ltP B T (pk B s) = true → ∀ i (h1 : i < T.length) (h2 : i < s.length), s[i] < T[i]
  | t::T, a::s, h, hb, g, i, h1, h2 => by
    have ha := hb a (by simp)
    simp only [ltP,pk,Bool.and_eq_true] at g
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.add_mul_div_left _ _ hB,Nat.div_eq_of_lt ha,Nat.zero_add] at g
    cases i with
    | zero => simpa [Nat.blt_eq] using g.1
    | succ i => simpa using ltP_ok hB T s (by simpa using h) (fun b hb' => hb b (by simp [hb'])) g.2 i (by simpa using h1) (by simpa using h2)
/-- lanes given by a function -/
def lan (n : Nat) (f : Nat → Nat) : List Nat := (List.range n).map f
theorem lan_len (n f) : (lan n f).length = n := by simp [lan]
theorem pk_add (B : Nat) (f g : Nat → Nat) : ∀ l : List Nat, pk B (l.map f) + pk B (l.map g) = pk B (l.map fun i => f i + g i)
  | [] => rfl
  | a::l => by simp only [List.map_cons,pk]; rw [← pk_add B f g l]; grind
theorem lan_add (n B f g) : pk B (lan n f) + pk B (lan n g) = pk B (lan n fun i => f i + g i) := pk_add _ _ _ _

/-- digit list and value -/
def val (g : List (Nat → Nat)) (t : List Nat) (i : Nat) : Nat := match g, t with
  | c::g, a::t => a * c i + val g t i
  | _, _ => 0
def tot (g : List (Nat → Nat)) (i : Nat) : Nat := match g with
  | [] => 0
  | c::g => c i + tot g i
def dig (t : List Nat) : Prop := ∀ x ∈ t, x ≤ 2
theorem val_le (i : Nat) : ∀ (g : List (Nat → Nat)) (t : List Nat), dig t → val g t i ≤ 2 * tot g i
  | [], t, _ => by cases t <;> simp [val]
  | c::g, [], _ => by simp [val]
  | c::g, a::t, h => by
    have := val_le i g t (fun x hx => h x (by simp [hx]))
    have := h a (by simp); have := Nat.mul_le_mul_right (c i) this
    simp only [val,tot]; omega
def rems (n B : Nat) : List (Nat → Nat) → List Nat
  | [] => []
  | c::g => pk B (lan n fun i => 2 * tot (c::g) i) :: rems n B g
def cod (c : Nat) : List Nat → Nat
  | [] => c
  | a::t => cod (3*c+a) t

def GoodP (n : Nat) (T : Nat → Nat) (K : List Nat) (g : List (Nat → Nat)) (s : Nat → Nat) (t : List Nat) (c : Nat) : Prop :=
  (∀ i, i < n → T i < s i + val g t i) ∨ (∀ i, i < n → s i + val g t i < T i) ∨ cod c t ∈ K

theorem chkP_ok {n B : Nat} (hB : 0 < B) (T : Nat → Nat) (K : List Nat) : ∀ (g : List (Nat → Nat)) (s : Nat → Nat) (t : List Nat) (c : Nat),
    (∀ i, i < n → s i + 2 * tot g i < B) → t.length = g.length → dig t →
    chkP B (lan n T) K (g.map fun c => pk B (lan n c)) (rems n B g) (pk B (lan n s)) c = true → GoodP n T K g s t c
  | g, s, t, c, hs, ht, hd, h => by
    have G : gtP B (lan n T) (pk B (lan n s)) = true → GoodP n T K g s t c := fun h => Or.inl fun i hi => by
      have := gtP_ok hB (lan n T) (lan n s) (by simp [lan_len]) (by
        intro a ha; obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha; have := hs j (List.mem_range.mp hj); omega) h i (by simp [lan_len,hi]) (by simp [lan_len,hi])
      simp [lan] at this; omega
    have Lt : ltP B (lan n T) (pk B (lan n fun i => s i + 2 * tot g i)) = true → GoodP n T K g s t c := fun h => Or.inr (Or.inl fun i hi => by
      have := ltP_ok hB (lan n T) (lan n fun i => s i + 2 * tot g i) (by simp [lan_len]) (by
        intro a ha; obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha; exact hs j (List.mem_range.mp hj)) h i (by simp [lan_len,hi]) (by simp [lan_len,hi])
      have v := val_le i g t hd
      simp [lan] at this; omega)
    match g, t, ht with
    | [], [], _ =>
      simp only [List.map_nil,chkP,leafP,Bool.or_eq_true] at h
      rcases h with h|h|h
      · exact G h
      · exact Lt (by simpa [tot] using h)
      · obtain ⟨k,hk,e⟩ := List.any_eq_true.mp h
        refine Or.inr (Or.inr ?_); unfold cod; rw [← Nat.eq_of_beq_eq_true e]; exact hk
    | p::g, a::t, ht =>
      simp only [List.map_cons,rems,chkP,Bool.or_eq_true,Bool.and_eq_true] at h
      rw [lan_add] at h
      rcases h with h|h|⟨h0,h1,h2⟩
      · exact G h
      · exact Lt h
      · have ht' : t.length = g.length := by simpa using ht
        have hd' : dig t := fun x hx => hd x (by simp [hx])
        have ha := hd a (by simp)
        have hs' : ∀ i, i < n → s i + 2 * p i + 2 * tot g i < B := by
          intro i hi; have := hs i hi; simp only [tot] at this; omega
        have fin : ∀ s' : Nat → Nat, GoodP n T K g s' t (3*c+a) → (∀ i, s' i = s i + a * p i) → GoodP n T K (p::g) s (a::t) c := by
          intro s' q e
          have v : ∀ i, s i + val (p::g) (a::t) i = s' i + val g t i := by intro i; rw [e i]; simp only [val]; omega
          rcases q with q|q|q
          · exact Or.inl fun i hi => by rw [v i]; exact q i hi
          · exact Or.inr (Or.inl fun i hi => by rw [v i]; exact q i hi)
          · exact Or.inr (Or.inr q)
        match a, ha with
        | 0, _ => exact fin _ (chkP_ok hB T K g s t _ (fun i hi => by have := hs' i hi; omega) ht' hd' h2) (fun i => by omega)
        | 1, _ =>
          rw [lan_add] at h0
          exact fin _ (chkP_ok hB T K g (fun i => s i + p i) t _ (fun i hi => by have := hs' i hi; omega) ht' hd' h0) (fun i => by omega)
        | 2, _ =>
          have e : pk B (lan n s) + 2 * pk B (lan n p) = pk B (lan n fun i => s i + 2 * p i) := by
            rw [Nat.two_mul,← Nat.add_assoc,lan_add,lan_add]; congr 2; funext i; omega
          rw [e] at h1
          exact fin _ (chkP_ok hB T K g (fun i => s i + 2 * p i) t _ (fun i hi => by have := hs' i hi; omega) ht' hd' h1) (fun i => by omega)

def dg (w : L) : List Nat := w.map fun x => (x+1).toNat
def gs (C : List L) : List (Nat → Nat) := C.map fun c i => (at' i c).toNat
theorem dg_ok {w : L} (h : Tern w) : dig (dg w) := by
  intro x hx; obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  rcases h y hy with e|e|e <;> subst e <;> decide
theorem dg_inj : ∀ {v w : L}, Tern v → Tern w → dg v = dg w → v = w
  | [], [], _, _, _ => rfl
  | [], _::_, _, _, h => by simp [dg] at h
  | _::_, [], _, _, h => by simp [dg] at h
  | x::v, y::w, hv, hw, h => by
    simp only [dg,List.map_cons,List.cons.injEq] at h
    have := dg_inj (fun z hz => hv z (by simp [hz])) (fun z hz => hw z (by simp [hz])) h.2
    have a := hv x (by simp); have b := hw y (by simp)
    rw [this]; congr 1; omega
theorem cod_inj : ∀ (s t : List Nat) (a b : Nat), s.length = t.length → dig s → dig t → cod a s = cod b t → a = b ∧ s = t
  | [], [], a, b, _, _, _, h => ⟨h,rfl⟩
  | x::s, y::t, a, b, hl, hs, ht, h => by
    have := cod_inj s t _ _ (by simpa using hl) (fun z hz => hs z (by simp [hz])) (fun z hz => ht z (by simp [hz])) h
    have p := hs x (by simp); have q := ht y (by simp)
    exact ⟨by omega,by rw [this.2]; congr 1; omega⟩
theorem val_phi (i : Nat) : ∀ (C : List L) (w : L), (∀ c ∈ C, 0 ≤ at' i c) → w.length = C.length → Tern w →
    (val (gs C) (dg w) i : Int) = phi C i w + tot (gs C) i
  | [], [], _, _, _ => rfl
  | c::C, x::w, h, hl, ht => by
    have a := h c (by simp)
    have := val_phi i C w (fun c hc => h c (by simp [hc])) (by simpa using hl) (fun y hy => ht y (by simp [hy]))
    simp only [gs,dg,List.map_cons,val,tot,phi,dot] at *
    rcases ht x (by simp) with e|e|e <;> subst e <;> simp <;> omega
/-- the `2n+1` exceptional vectors -/
def exc (n : Nat) (X : List L) : List L := zeros n :: (X ++ X.map neg)
/-- correctness of the packed literals -/
def chkPack (n B : Nat) (X C : List L) (T K ps rs : List Nat) : Bool :=
  decide (0 < B) && ((List.range n).all (fun i => decide (2 * tot (gs C) i < B)) && (lan n (tot (gs C)) == T &&
   ((exc n X).map (fun w => cod 0 (dg w)) == K && ((gs C).map (fun c => pk B (lan n c)) == ps && rems n B (gs C) == rs))))
theorem pk_zero (B : Nat) : ∀ l : List Nat, pk B (l.map fun _ => 0) = 0
  | [] => rfl
  | a::l => by simp only [List.map_cons,pk,pk_zero B l]; simp

theorem mk_smp' {n : Nat} {X C : List L} {d : Int} {Y : List Row} (h1 : chkLin n X C d Y = true)
    (h2 : ∀ w : L, w.length = n → Tern w → (∀ x ∈ X, x.length = n ∧ Tern x) → C.length = n → (∀ i, i < n → ∀ c ∈ C, 0 < at' i c) →
      (∀ i, i < n → 0 < phi C i w) ∨ (∀ i, i < n → phi C i w < 0) ∨ (∀ x ∈ w, x = 0) ∨ ∃ x ∈ X, w = x ∨ w = neg x) : Smp n X C d Y := by
  simp only [chkLin,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,List.mem_range] at h1
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10⟩ := h1
  have rowm : ∀ i, i < n → rowx X i ∈ X := by
    intro i hi; unfold rowx; rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega)]; simp
  have cp : ∀ i, i < n → ∀ c ∈ C, 0 < at' i c := by
    intro i hi c hc; have := a6 c hc
    unfold at'; rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega)]
    exact this.2 _ (by simp)
  refine ⟨a1,fun i hi => ⟨(a5 _ (rowm i hi)).1,tern_ok (a5 _ (rowm i hi)).2⟩,a4,a2,fun i hi j hj => a7 i hi j hj,?_,?_,?_,?_,?_,?_⟩
  · intro i hi x hx
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx; exact cp i hi c hc
  · intro w hw ht
    rcases h2 w hw ht (fun x hx => ⟨(a5 x hx).1,tern_ok (a5 x hx).2⟩) a4 cp with h|h|h|⟨x,hx,h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
      refine Or.inr (Or.inr (Or.inr ⟨j,by omega,?_⟩))
      have : rowx X j = X[j] := by unfold rowx; rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]; rfl
      rw [this]; exact h
  · intro r hr; obtain ⟨b1,b2,b3,_⟩ := a8 r hr; exact ⟨b1,tern_ok b2,b3⟩
  · intro e; subst e; simp at a9
  · intro r hr; obtain ⟨_,_,_,b4⟩ := a8 r hr
    rcases Bool.or_eq_true_iff.mp b4 with b|b
    · exact Or.inl fun i hi => by simpa using List.all_eq_true.mp b i (List.mem_range.mpr hi)
    · obtain ⟨j,hj,e⟩ := List.any_eq_true.mp b
      exact Or.inr ⟨j,List.mem_range.mp hj,by simpa using e⟩
  · intro k
    by_cases hk : k < n
    · exact a10 k hk
    · exact S_zero _ _ _ (fun r hr => at_long (a8 r hr).1 (by omega))

theorem mk_fast {n B : Nat} {X C : List L} {d : Int} {Y : List Row} {T K ps rs : List Nat} (h1 : chkLin n X C d Y = true)
    (h2 : chkPack n B X C T K ps rs = true) (h3 : chkP B T K ps rs 0 0 = true) : Smp n X C d Y := by
  refine mk_smp' h1 fun w hw ht hX hC hp => ?_
  simp only [chkPack,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,List.mem_range] at h2
  obtain ⟨hB,b1,e1,e2,e3,e4⟩ := h2
  subst e1 e2 e3 e4
  have z : pk B (lan n fun _ => 0) = 0 := pk_zero _ _
  have h := chkP_ok hB (tot (gs C)) _ (gs C) (fun _ => 0) (dg w) 0 (fun i hi => by have := b1 i hi; omega) (by simp [dg,gs]; omega) (dg_ok ht)
    (by rw [z]; exact h3)
  have v : ∀ i, i < n → (val (gs C) (dg w) i : Int) = phi C i w + tot (gs C) i := fun i hi =>
    val_phi i C w (fun c hc => Int.le_of_lt (hp i hi c hc)) (by omega) ht
  rcases h with h|h|h
  · exact Or.inl fun i hi => by have : tot (gs C) i < 0 + val (gs C) (dg w) i := h i hi; have := v i hi; omega
  · exact Or.inr (Or.inl fun i hi => by have : 0 + val (gs C) (dg w) i < tot (gs C) i := h i hi; have := v i hi; omega)
  · obtain ⟨u,hu,e⟩ := List.mem_map.mp h
    have key : u.length = n → Tern u → w = u := fun hl hu => by
      have := (cod_inj (dg u) (dg w) 0 0 (by simp [dg]; omega) (dg_ok hu) (dg_ok ht) e).2
      exact (dg_inj hu ht this).symm
    have nt : ∀ x : L, Tern x → Tern (neg x) := by
      intro x hx y hy; obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      rcases hx z hz with e|e|e <;> subst e <;> decide
    rcases List.mem_cons.mp hu with g|g
    · subst g
      have := key (by simp [zeros]) (fun x hx => Or.inr (Or.inl (List.mem_replicate.mp hx).2))
      exact Or.inr (Or.inr (Or.inl fun x hx => by rw [this] at hx; exact (List.mem_replicate.mp hx).2))
    · rcases List.mem_append.mp g with g|g
      · exact Or.inr (Or.inr (Or.inr ⟨u,g,Or.inl (key (hX u g).1 (hX u g).2)⟩))
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp g
        exact Or.inr (Or.inr (Or.inr ⟨x,hx,Or.inr (key (by simp [neg,(hX x hx).1]) (nt x (hX x hx).2))⟩))
end PFN
