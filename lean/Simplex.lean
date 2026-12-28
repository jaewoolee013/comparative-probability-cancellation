import Upper
import Ext
import Main
/-! A sufficient condition for `f(n) = n+1`: a simplicial chamber of the ternary arrangement all of
whose vertices are simple. `X` = its `n` facet vectors, `C k` = the values of the `n` dual functionals on atom `k`. -/
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PFN
/-- `i`-th functional evaluated at `w` -/
def phi (C : List L) (i : Nat) (w : L) : Int := dot (C.map (at' i)) w
def rowx (X : List L) (i : Nat) : L := X.getD i []

structure Smp (n : Nat) (X C : List L) (d : Int) (Y : List Row) : Prop where
  hn : 3 ≤ n
  xlen : ∀ i, i < n → (rowx X i).length = n ∧ Tern (rowx X i)
  clen : C.length = n
  hd : 0 < d
  dual : ∀ i, i < n → ∀ j, j < n → phi C i (rowx X j) = if i = j then d else 0
  pos : ∀ i, i < n → ∀ x ∈ C.map (at' i), 0 < x
  cls : ∀ w, w.length = n → Tern w → (∀ i, i < n → 0 < phi C i w) ∨ (∀ i, i < n → phi C i w < 0) ∨
    (∀ x ∈ w, x = 0) ∨ ∃ j, j < n ∧ (w = rowx X j ∨ w = neg (rowx X j))
  ylen : ∀ r ∈ Y, r.2.length = n ∧ Tern r.2 ∧ 0 < r.1
  yne : Y ≠ []
  ymem : ∀ r ∈ Y, (∀ i, i < n → 0 < phi C i r.2) ∨ ∃ j, j < n ∧ r.2 = neg (rowx X j)
  yzero : ∀ k, S (fun r : Row => at' k r.2) (Y.map (·.1)) Y = 0

/-- the order: the chamber's order with all `n` facets reversed -/
def Flip (n : Nat) (X C : List L) (A B : Ev n) : Prop :=
  (∀ i, i < n → 0 < phi C i (chi A B)) ∨ ∃ j, j < n ∧ chi A B = neg (rowx X j)

variable {n : Nat} {X C : List L} {d : Int} {Y : List Row}
theorem phi_neg (C : List L) (i : Nat) (w : L) : phi C i (neg w) = - phi C i w := dot_neg _ _
theorem neg_neg' : ∀ w : L, neg (neg w) = w
  | [] => rfl
  | x::w => by have := neg_neg' w; simp only [neg,List.map_cons] at *; rw [this]; congr 1; omega
theorem Smp.phiAdd (E : Smp n X C d Y) (i : Nat) (A B D : Ev n) :
    phi C i (chi A D) = phi C i (chi A B) + phi C i (chi B D) := by
  unfold phi
  obtain ⟨P,h⟩ := pf (p := C.map (at' i)) (n := n) (by simp [E.clen])
  rw [← h]; simp only [wt_chi]; omega

theorem third {n j k : Nat} (hn : 3 ≤ n) : ∃ i, i < n ∧ i ≠ j ∧ i ≠ k := by
  by_cases a0 : 0 ≠ j ∧ 0 ≠ k
  · exact ⟨0,by omega,a0⟩
  · by_cases a1 : 1 ≠ j ∧ 1 ≠ k
    · exact ⟨1,by omega,a1⟩
    · exact ⟨2,by omega,by omega,by omega⟩
/-- values of the functionals on an element of the order -/
theorem Smp.val (E : Smp n X C d Y) {A B : Ev n} (h : Flip n X C A B) :
    (∀ i, i < n → 0 < phi C i (chi A B)) ∨
    ∃ j, j < n ∧ ∀ i, i < n → phi C i (chi A B) = if i = j then -d else 0 := by
  rcases h with h|⟨j,hj,h⟩
  · exact Or.inl h
  · refine Or.inr ⟨j,hj,fun i hi => ?_⟩
    rw [h,phi_neg,E.dual i hi j hj]; split <;> simp

theorem Smp.comparative (E : Smp n X C d Y) : Comparative (Flip n X C) where
  asymm := by
    intro A B h g
    have hn := E.hn
    have hd := E.hd
    have F : ∀ i, phi C i (chi B A) = - phi C i (chi A B) := fun i => by rw [chi_neg A B]; exact phi_neg _ _ _
    rcases E.val h with h|⟨j,hj,h⟩ <;> rcases E.val g with g|⟨k,hk,g⟩
    · have := h 0 (by omega); have := g 0 (by omega); have := F 0; omega
    · obtain ⟨i,hi,n1,_⟩ := third (j := k) (k := k) hn
      have a := g i hi; rw [if_neg n1] at a
      have := h i hi; have := F i; omega
    · obtain ⟨i,hi,n1,_⟩ := third (j := j) (k := j) hn
      have a := h i hi; rw [if_neg n1] at a
      have := g i hi; have := F i; omega
    · have a := h j hj; rw [if_pos rfl] at a
      have b := g j hj; have := F j
      split at b <;> omega
  trans := by
    intro A B D h g
    have hn := E.hn
    have hd := E.hd
    have AD := fun i => E.phiAdd i A B D
    rcases E.cls (chi A D) (chi_len _ _) (chi_tern _ _) with c|c|c|⟨m,hm,c|c⟩
    · exact Or.inl c
    · exfalso
      rcases E.val h with h|⟨j,hj,h⟩ <;> rcases E.val g with g|⟨k,hk,g⟩
      · have := h 0 (by omega); have := g 0 (by omega); have := AD 0; have := c 0 (by omega); omega
      · obtain ⟨i,hi,n1,_⟩ := third (j := k) (k := k) hn
        have a := g i hi; rw [if_neg n1] at a
        have := h i hi; have := AD i; have := c i hi; omega
      · obtain ⟨i,hi,n1,_⟩ := third (j := j) (k := j) hn
        have a := h i hi; rw [if_neg n1] at a
        have := g i hi; have := AD i; have := c i hi; omega
      · obtain ⟨i,hi,n1,n2⟩ := third (j := j) (k := k) hn
        have a := h i hi; rw [if_neg n1] at a
        have b := g i hi; rw [if_neg n2] at b
        have := AD i; have := c i hi; omega
    · exfalso
      have c0 : ∀ i, phi C i (chi A D) = 0 := by
        intro i
        rw [chi_zero A D c]
        have := phi_neg C i (chi D D); rw [← chi_neg] at this; omega
      rcases E.val h with h|⟨j,hj,h⟩ <;> rcases E.val g with g|⟨k,hk,g⟩
      · have := h 0 (by omega); have := g 0 (by omega); have := AD 0; have := c0 0; omega
      · obtain ⟨i,hi,n1,_⟩ := third (j := k) (k := k) hn
        have a := g i hi; rw [if_neg n1] at a
        have := h i hi; have := AD i; have := c0 i; omega
      · obtain ⟨i,hi,n1,_⟩ := third (j := j) (k := j) hn
        have a := h i hi; rw [if_neg n1] at a
        have := g i hi; have := AD i; have := c0 i; omega
      · have a := h j hj; rw [if_pos rfl] at a
        have b := g j hj
        have := AD j; have := c0 j; split at b <;> omega
    · exfalso
      have c1 : ∀ i, i < n → phi C i (chi A D) = if i = m then d else 0 := fun i hi => by rw [c,E.dual i hi m hm]
      rcases E.val h with h|⟨j,hj,h⟩ <;> rcases E.val g with g|⟨k,hk,g⟩
      · obtain ⟨i,hi,n1,_⟩ := third (j := m) (k := m) hn
        have b := c1 i hi; rw [if_neg n1] at b
        have := h i hi; have := g i hi; have := AD i; omega
      · obtain ⟨i,hi,n1,n2⟩ := third (j := m) (k := k) hn
        have b := c1 i hi; rw [if_neg n1] at b
        have a := g i hi; rw [if_neg n2] at a
        have := h i hi; have := AD i; omega
      · obtain ⟨i,hi,n1,n2⟩ := third (j := m) (k := j) hn
        have b := c1 i hi; rw [if_neg n1] at b
        have a := h i hi; rw [if_neg n2] at a
        have := g i hi; have := AD i; omega
      · have b := c1 m hm; rw [if_pos rfl] at b
        have a1 := h m hm; have a2 := g m hm; have := AD m
        split at a1 <;> split at a2 <;> omega
    · exact Or.inr ⟨m,hm,c⟩
  total := by
    intro A B hne
    rcases E.cls (chi A B) (chi_len _ _) (chi_tern _ _) with c|c|c|⟨m,hm,c|c⟩
    · exact Or.inl (Or.inl c)
    · refine Or.inr (Or.inl fun i hi => ?_)
      rw [chi_neg A B,phi_neg]; have := c i hi; omega
    · exact absurd (chi_zero _ _ c) hne
    · exact Or.inr (Or.inr ⟨m,hm,by rw [chi_neg A B,c]⟩)
    · exact Or.inl (Or.inr ⟨m,hm,c⟩)
  positive := by
    intro A hA
    refine Or.inl fun i hi => ?_
    unfold phi
    obtain ⟨P,h⟩ := pf (p := C.map (at' i)) (n := n) (by simp [E.clen])
    have hP : ∀ k, 0 < P k := fun k => E.pos i hi _ (by rw [← h]; simp)
    rw [← h,wt_chi,wt_empty]
    obtain ⟨a,b⟩ := wt_pos P A hP
    rcases Int.lt_or_eq_of_le a with g|g
    · omega
    · exact absurd (b g) hA
  common := by
    intro A B D h g
    unfold Flip; rw [chi_common A B D h g]

theorem Smp.notRep (E : Smp n X C d Y) : ¬ Representable (Flip n X C) := by
  rintro ⟨q,_,hq⟩
  have h1 : ∀ r ∈ Y, 0 < dot (List.ofFn q) r.2 := by
    intro r hr
    obtain ⟨A,B,e⟩ := chi_split r.2 (E.ylen r hr).1 (E.ylen r hr).2.1
    have := (hq A B).mp (by unfold Flip; rw [e]; exact E.ymem r hr)
    rw [← e,wt_chi]; omega
  have h2 := S_pos (fun r => dot (List.ofFn q) r.2) Y E.yne (fun r hr => ⟨(E.ylen r hr).2.2,h1 r hr⟩)
  have h3 := S_dot (Y.map (·.1)) Y (List.ofFn q) n (by simp) (fun r hr => (E.ylen r hr).1) E.yzero
  omega

/-- a finite list meeting `n+1` different classes has at least `n+1` members -/
theorem classes {α : Type} (P : α → Nat → Prop) : ∀ (m : Nat) (l : List α),
    (∀ j, j < m → ∃ a ∈ l, P a j) → (∀ a ∈ l, ∀ i j, P a i → P a j → i = j) → m ≤ l.length
  | 0, _, _, _ => Nat.zero_le _
  | m+1, l, h, u => by
    obtain ⟨a,ha,pa⟩ := h m (by omega)
    obtain ⟨s,t,rfl⟩ := List.append_of_mem ha
    have := classes P m (s++t) (fun j hj => by
      obtain ⟨b,hb,pb⟩ := h j (by omega)
      rcases List.mem_append.mp hb with g|g
      · exact ⟨b,by simp [g],pb⟩
      · rcases List.mem_cons.mp g with g|g
        · subst g; have := u b ha _ _ pa pb; omega
        · exact ⟨b,by simp [g],pb⟩) (fun b hb => u b (by
          rcases List.mem_append.mp hb with g|g
          · simp [g]
          · simp [g]))
    simp at this ⊢; omega

theorem ts_nonneg (f : L → Int) : ∀ l : List Row, (∀ t ∈ l, 0 ≤ t.1 * f t.2) → 0 ≤ ts f l
  | [], _ => Int.le_refl _
  | t::l, h => by
    have := h t (by simp); have := ts_nonneg f l (fun r hr => h r (by simp [hr]))
    simp only [ts,List.map_cons,List.sum_cons] at *; omega
theorem ts_pos (f : L → Int) : ∀ l : List Row, (∀ t ∈ l, 0 ≤ t.1 * f t.2) → (∃ t ∈ l, 0 < t.1 * f t.2) → 0 < ts f l
  | [], _, h => by obtain ⟨_,h,_⟩ := h; simp at h
  | t::l, h, ⟨r,hr,hr'⟩ => by
    have a := h t (by simp); have b := ts_nonneg f l (fun r hr => h r (by simp [hr]))
    rcases List.mem_cons.mp hr with e|e
    · subst e; simp only [ts,List.map_cons,List.sum_cons] at *; omega
    · have := ts_pos f l (fun r hr => h r (by simp [hr])) ⟨r,e,hr'⟩
      simp only [ts,List.map_cons,List.sum_cons] at *; omega
theorem ts_negf (f : L → Int) (l : List Row) : ts (fun w => - f w) l = - ts f l := by
  induction l with
  | nil => rfl
  | cons t l ih => simp only [ts,List.map_cons,List.sum_cons] at *; rw [ih]; grind

/-- every cancellation of the flipped order needs at least `n+1` comparisons -/
theorem Smp.noCancel (E : Smp n X C d Y) (m : Nat) (h1 : 1 ≤ m) (h2 : m ≤ n) : ¬ Cancel (Flip n X C) m := by
  rintro ⟨l,hl,_,hr,ht⟩
  have hn := E.hn
  have hd := E.hd
  let r : List Row := l.map fun t => ((t.2:Int),chi t.1.1 t.1.2)
  have rz : ∀ k, ts (at' k) r = 0 := by
    intro k
    by_cases hk : k < n
    · have := ht ⟨k,hk⟩
      unfold PFN.total at this; simp only [ts,r,List.map_map]
      rw [← this]; congr 1; apply List.map_congr_left; intro t _
      simp only [Function.comp]; rw [chi_at _ _ ⟨k,hk⟩]
    · simp only [ts,r,List.map_map]
      rw [show (l.map ((fun t : Row => t.1 * at' k t.2) ∘ fun t => ((t.2:Int),chi t.1.1 t.1.2))) = l.map fun _ => 0 from
        List.map_congr_left fun t _ => by simp only [Function.comp]; rw [chi_out _ _ _ (by omega)]; simp]
      exact sum_zero _
  have pz : ∀ i, ts (phi C i) r = 0 := fun i => dot_ts (C.map (at' i)) n (by simp [E.clen]) r (by
    intro t ht; obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht; exact chi_len _ _) rz
  -- class of a comparison
  let P : Cmp n → Nat → Prop := fun t j =>
    (j < n ∧ ∀ i, i < n → phi C i (chi t.1.1 t.1.2) = if i = j then -d else 0) ∨
    (j = n ∧ ∀ i, i < n → 0 < phi C i (chi t.1.1 t.1.2))
  have cl : ∀ t ∈ l, 0 < (t.2:Int) ∧ ∃ j, P t j := by
    intro t ht
    refine ⟨by have := (hr t ht).2; omega,?_⟩
    rcases E.val (hr t ht).1 with h|⟨j,hj,h⟩
    · exact ⟨n,Or.inr ⟨rfl,h⟩⟩
    · exact ⟨j,Or.inl ⟨hj,h⟩⟩
  -- a comparison of the positive kind occurs
  have top : ∃ t ∈ l, P t n := by
    apply Classical.byContradiction; intro no
    have all : ∀ t ∈ l, ∃ j, j < n ∧ ∀ i, i < n → phi C i (chi t.1.1 t.1.2) = if i = j then -d else 0 := by
      intro t ht
      obtain ⟨_,j,h|h⟩ := cl t ht
      · exact ⟨j,h⟩
      · exact absurd ⟨t,ht,Or.inr ⟨rfl,h.2⟩⟩ no
    obtain ⟨t,ht⟩ : ∃ t, t ∈ l := by
      cases l with
      | nil => simp at hl; omega
      | cons t _ => exact ⟨t,by simp⟩
    obtain ⟨j,hj,h⟩ := all t ht
    have := ts_pos (fun w => - phi C j w) r (by
      intro u hu; obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
      obtain ⟨k,hk,g⟩ := all t ht
      show 0 ≤ (t.2:Int) * -(phi C j (chi t.1.1 t.1.2))
      rw [g j hj]; exact Int.mul_nonneg (by omega) (by split <;> omega)) ⟨_,List.mem_map.mpr ⟨t,ht,rfl⟩,by
        show 0 < (t.2:Int) * -(phi C j (chi t.1.1 t.1.2))
        rw [h j hj,if_pos rfl]; exact Int.mul_pos (cl t ht).1 (by omega)⟩
    rw [ts_negf,pz j] at this; simp at this
  have each : ∀ j, j < n+1 → ∃ t ∈ l, P t j := by
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj|hj
    · apply Classical.byContradiction; intro no
      obtain ⟨t,ht,g|g⟩ := top
      · omega
      have := ts_pos (phi C j) r (by
        intro u hu; obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
        obtain ⟨tp,k,⟨hk,g⟩|⟨_,g⟩⟩ := cl t ht
        · have : j ≠ k := fun e => no ⟨t,ht,Or.inl ⟨hj,by rw [e]; exact g⟩⟩
          show 0 ≤ (t.2:Int) * (phi C j (chi t.1.1 t.1.2))
          rw [g j hj,if_neg this]; simp
        · exact Int.le_of_lt (Int.mul_pos tp (g j hj))) ⟨_,List.mem_map.mpr ⟨t,ht,rfl⟩,Int.mul_pos (cl t ht).1 (g.2 j hj)⟩
      rw [pz j] at this; omega
    · rw [hj]; exact top
  have := classes P (n+1) l each (by
    intro t ht i j a b
    rcases a with ⟨hi,a⟩|⟨hi,a⟩ <;> rcases b with ⟨hj,b⟩|⟨hj,b⟩
    · have x := a i hi; have y := b i hi; rw [if_pos rfl] at x
      split at y <;> omega
    · have x := a i hi; have y := b i hi; rw [if_pos rfl] at x; omega
    · have x := a j hj; have y := b j hj; rw [if_pos rfl] at y; omega
    · omega)
  omega

/-- the conjecture `f(n) = n` fails at every `n` with such a configuration -/
theorem Smp.f_eq (E : Smp n X C d Y) (h7 : 7 ≤ n) : IsF n (n+1) := by
  refine ⟨f_upper n,fun k hk => ?_⟩
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with g|g
  · exact (lower n h7 k g).2
  · rw [g]; intro s
    exact E.notRep (s _ E.comparative trivial fun m h4 hm => E.noCancel m (by omega) hm)
end PFN
