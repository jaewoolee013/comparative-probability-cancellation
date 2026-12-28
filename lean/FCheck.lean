import Simplex
/-! A pruned exhaustive test, with proof of soundness, that produces the data `Smp`. -/
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PFN
def addL : L → L → L
  | a::as, b::bs => (a+b) :: addL as bs
  | _, _ => []
def subL : L → L → L
  | a::as, b::bs => (a-b) :: subL as bs
  | _, _ => []
/-- `s > r` in every place -/
def gtL : L → L → Bool
  | a::as, b::bs => decide (b < a) && gtL as bs
  | _, _ => true
/-- `s < -r` in every place -/
def ltN : L → L → Bool
  | a::as, b::bs => decide (a+b < 0) && ltN as bs
  | _, _ => true
def zeros (n : Nat) : L := List.replicate n 0
def bnd (n : Nat) : List L → L
  | [] => zeros n
  | c::cs => addL c (bnd n cs)
def bnds (n : Nat) : List L → List L
  | [] => []
  | c::cs => bnd n (c::cs) :: bnds n cs
def leaf (n : Nat) (X : List L) (s pre : L) : Bool :=
  gtL s (zeros n) || (ltN s (zeros n) || (pre.all (· == 0) || X.any fun x => pre.reverse == x || pre.reverse == neg x))
def chk (n : Nat) (X : List L) : List L → List L → L → L → Bool
  | [], _, s, pre => leaf n X s pre
  | c::cs, r::rs, s, pre => gtL s r || (ltN s r ||
      (chk n X cs rs s (0::pre) && (chk n X cs rs (addL s c) (1::pre) && chk n X cs rs (subL s c) (-1::pre))))
  | _::_, [], _, _ => false

theorem at_cons_succ (a : Int) (w : L) (k : Nat) : at' (k+1) (a::w) = at' k w := by simp [at']
theorem at_cons_zero (a : Int) (w : L) : at' 0 (a::w) = a := by simp [at']
theorem addL_at : ∀ (s c : L) (k : Nat), s.length = c.length → at' k (addL s c) = at' k s + at' k c
  | [], [], k, _ => by simp [addL,at']
  | a::s, b::c, 0, _ => by simp [addL,at_cons_zero]
  | a::s, b::c, k+1, h => by rw [addL]; simp only [at_cons_succ]; exact addL_at s c k (by simpa using h)
theorem subL_at : ∀ (s c : L) (k : Nat), s.length = c.length → at' k (subL s c) = at' k s - at' k c
  | [], [], k, _ => by simp [subL,at']
  | a::s, b::c, 0, _ => by simp [subL,at_cons_zero]
  | a::s, b::c, k+1, h => by rw [subL]; simp only [at_cons_succ]; exact subL_at s c k (by simpa using h)
theorem addL_len : ∀ (s c : L), s.length = c.length → (addL s c).length = s.length
  | [], [], _ => rfl
  | a::s, b::c, h => by simp only [addL,List.length_cons,addL_len s c (by simpa using h)]
theorem subL_len : ∀ (s c : L), s.length = c.length → (subL s c).length = s.length
  | [], [], _ => rfl
  | a::s, b::c, h => by simp only [subL,List.length_cons,subL_len s c (by simpa using h)]
theorem gtL_at : ∀ (s r : L) (k : Nat), s.length = r.length → k < s.length → gtL s r = true → at' k r < at' k s
  | a::s, b::r, 0, _, _, h => by simp only [gtL,Bool.and_eq_true] at h; simp only [at_cons_zero]; exact of_decide_eq_true h.1
  | a::s, b::r, k+1, h, hk, g => by
    simp only [gtL,Bool.and_eq_true] at g; simp only [at_cons_succ]
    exact gtL_at s r k (by simpa using h) (by simpa using hk) g.2
theorem ltN_at : ∀ (s r : L) (k : Nat), s.length = r.length → k < s.length → ltN s r = true → at' k s + at' k r < 0
  | a::s, b::r, 0, _, _, h => by simp only [ltN,Bool.and_eq_true] at h; simp only [at_cons_zero]; exact of_decide_eq_true h.1
  | a::s, b::r, k+1, h, hk, g => by
    simp only [ltN,Bool.and_eq_true] at g; simp only [at_cons_succ]
    exact ltN_at s r k (by simpa using h) (by simpa using hk) g.2
theorem zeros_at (n k : Nat) : at' k (zeros n) = 0 := at_all (fun x h => (List.mem_replicate.mp h).2) k
theorem bnd_len {n : Nat} : ∀ cs : List L, (∀ c ∈ cs, c.length = n) → (bnd n cs).length = n
  | [], _ => by simp [bnd,zeros]
  | c::cs, h => by
    have a := h c (by simp); have b := bnd_len cs (fun c hc => h c (by simp [hc]))
    rw [bnd,addL_len _ _ (by omega)]; exact a

/-- partial sums dominate the remaining columns -/
theorem bnd_ok {n : Nat} (k : Nat) : ∀ (cs : List L) (w : L), (∀ c ∈ cs, c.length = n ∧ 0 ≤ at' k c) → Tern w →
    dot (cs.map (at' k)) w ≤ at' k (bnd n cs) ∧ -(at' k (bnd n cs)) ≤ dot (cs.map (at' k)) w ∧ 0 ≤ at' k (bnd n cs)
  | [], w, _, _ => by simp [bnd,zeros_at,dot]
  | c::cs, w, h, t => by
    have a := h c (by simp)
    have hl := bnd_len cs (fun c hc => (h c (by simp [hc])).1)
    rw [bnd,addL_at _ _ _ (by omega)]
    match w, t with
    | [], t =>
      have := (bnd_ok k cs [] (fun c hc => h c (by simp [hc])) t).2.2
      simp only [List.map_cons,dot]; omega
    | x::w, t =>
      have := bnd_ok k cs w (fun c hc => h c (by simp [hc])) (fun y hy => t y (by simp [hy]))
      simp only [List.map_cons,dot]
      rcases t x (by simp) with e|e|e <;> subst e <;> omega

def Good (n : Nat) (X C : List L) (s w pre : L) : Prop :=
  (∀ i, i < n → 0 < at' i s + phi C i w) ∨ (∀ i, i < n → at' i s + phi C i w < 0) ∨
    (∀ x ∈ pre.reverse ++ w, x = 0) ∨ ∃ x ∈ X, pre.reverse ++ w = x ∨ pre.reverse ++ w = neg x

theorem chk_ok {n : Nat} {X : List L} : ∀ (cs : List L) (s pre w : L), s.length = n →
    (∀ c ∈ cs, c.length = n ∧ ∀ k, k < n → 0 ≤ at' k c) → w.length = cs.length → Tern w →
    chk n X cs (bnds n cs) s pre = true → Good n X cs s w pre
  | [], s, pre, w, hs, _, hw, _, h => by
    have : w = [] := List.eq_nil_of_length_eq_zero (by simpa using hw)
    subst this
    unfold Good phi
    simp only [chk,leaf,Bool.or_eq_true] at h
    have hz : (zeros n).length = n := by simp [zeros]
    simp only [List.map_nil,dot,List.append_nil]
    rcases h with h|h|h|h
    · refine Or.inl fun i hi => ?_
      have := gtL_at s _ i (by omega) (by omega) h; rw [zeros_at] at this; omega
    · refine Or.inr (Or.inl fun i hi => ?_)
      have := ltN_at s _ i (by omega) (by omega) h; rw [zeros_at] at this; omega
    · refine Or.inr (Or.inr (Or.inl fun x hx => ?_))
      have := List.all_eq_true.mp h x (List.mem_reverse.mp hx); simpa using this
    · obtain ⟨x,hx,e⟩ := List.any_eq_true.mp h
      refine Or.inr (Or.inr (Or.inr ⟨x,hx,?_⟩))
      simpa using e
  | c::cs, s, pre, x::w, hs, hc, hw, ht, h => by
    have c0 := hc c (by simp)
    have hc' : ∀ c ∈ cs, c.length = n ∧ ∀ k, k < n → 0 ≤ at' k c := fun d hd => hc d (by simp [hd])
    have hw' : w.length = cs.length := by simpa using hw
    have ht' : Tern w := fun y hy => ht y (by simp [hy])
    have hb := bnd_len (n := n) (c::cs) (fun d hd => (hc d hd).1)
    simp only [bnds,chk,Bool.or_eq_true,Bool.and_eq_true] at h
    have ap : ∀ y : Int, (y::pre).reverse ++ w = pre.reverse ++ y::w := by intro y; simp
    rcases h with h|h|⟨h0,h1,h2⟩
    · refine Or.inl fun i hi => ?_
      have a := gtL_at s _ i (by omega) (by omega) h
      have := bnd_ok (n := n) i (c::cs) (x::w) (fun d hd => ⟨(hc d hd).1,(hc d hd).2 i hi⟩) ht
      unfold phi; omega
    · refine Or.inr (Or.inl fun i hi => ?_)
      have a := ltN_at s _ i (by omega) (by omega) h
      have := bnd_ok (n := n) i (c::cs) (x::w) (fun d hd => ⟨(hc d hd).1,(hc d hd).2 i hi⟩) ht
      unfold phi; omega
    · have fin : ∀ s' : L, Good n X cs s' w (x::pre) → (∀ i, i < n → at' i s' = at' i s + at' i c * x) →
          Good n X (c::cs) s (x::w) pre := by
        intro s' g e
        have v : ∀ i, i < n → at' i s + phi (c::cs) i (x::w) = at' i s' + phi cs i w := by
          intro i hi; rw [e i hi]; simp only [phi,List.map_cons,dot]; omega
        unfold Good at g ⊢
        rw [ap] at g
        rcases g with g|g|g
        · exact Or.inl fun i hi => by rw [v i hi]; exact g i hi
        · exact Or.inr (Or.inl fun i hi => by rw [v i hi]; exact g i hi)
        · exact Or.inr (Or.inr g)
      rcases ht x (by simp) with e|e|e <;> subst e
      · exact fin _ (chk_ok cs _ _ w (by rw [subL_len _ _ (by omega)]; exact hs) hc' hw' ht' h2)
          (fun i hi => by rw [subL_at _ _ _ (by omega)]; omega)
      · exact fin _ (chk_ok cs _ _ w hs hc' hw' ht' h0) (fun i hi => by omega)
      · exact fin _ (chk_ok cs _ _ w (by rw [addL_len _ _ (by omega)]; exact hs) hc' hw' ht' h1)
          (fun i hi => by rw [addL_at _ _ _ (by omega)]; omega)

def tern (w : L) : Bool := w.all fun x => x == -1 || (x == 0 || x == 1)
theorem tern_ok {w : L} (h : tern w = true) : Tern w := by
  intro x hx; have := List.all_eq_true.mp h x hx; simpa using this
/-- the small linear identities -/
def chkLin (n : Nat) (X C : List L) (d : Int) (Y : List Row) : Bool :=
  decide (3 ≤ n) && (decide (0 < d) && (X.length == n && (C.length == n && (X.all (fun x => x.length == n && tern x) &&
  (C.all (fun c => c.length == n && c.all fun x => decide (0 < x)) &&
  ((List.range n).all (fun i => (List.range n).all fun j => phi C i (rowx X j) == if i = j then d else 0) &&
  (Y.all (fun r => r.2.length == n && (tern r.2 && (decide (0 < r.1) &&
      ((List.range n).all (fun i => decide (0 < phi C i r.2)) || (List.range n).any fun j => r.2 == neg (rowx X j))))) &&
  (!Y.isEmpty && (List.range n).all fun k => S (fun r : Row => at' k r.2) (Y.map (·.1)) Y == 0))))))))

theorem mk_smp {n : Nat} {X C : List L} {d : Int} {Y : List Row} (h1 : chkLin n X C d Y = true)
    (h2 : chk n X C (bnds n C) (zeros n) [] = true) : Smp n X C d Y := by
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
    have := chk_ok C (zeros n) [] w (by simp [zeros]) (fun c hc => ⟨(a6 c hc).1,fun k hk => Int.le_of_lt (cp k hk c hc)⟩)
      (by omega) ht h2
    unfold Good at this
    simp only [zeros_at,List.reverse_nil,List.nil_append,Int.zero_add] at this
    rcases this with h|h|h|⟨x,hx,h⟩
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
end PFN
