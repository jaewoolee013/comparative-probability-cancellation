import Defs
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PFN
abbrev L := List Int
abbrev Row := Int × L
def dot : L → L → Int
  | x::xs, y::ys => x*y + dot xs ys
  | _, _ => 0
def neg (w : L) : L := w.map fun x => -x
def Tern (w : L) : Prop := ∀ x ∈ w, x = -1 ∨ x = 0 ∨ x = 1
def at' (k : Nat) (w : L) : Int := w.getD k 0
/-- aligned sum `Σ c_j f(r_j)` -/
def S {α : Type} (f : α → Int) : List Int → List α → Int
  | c::cs, r::rs => c * f r + S f cs rs
  | _, _ => 0

theorem dot_neg : ∀ p w, dot p (neg w) = - dot p w
  | [], _ => by simp [dot]
  | _::_, [] => by simp [dot,neg]
  | x::xs, y::ys => by
    have := dot_neg xs ys
    simp only [neg] at this
    simp only [dot,neg,List.map_cons,this]; grind

/-- the data of an extremal circuit -/
structure Ext (n : Nat) (p : L) (X : List Row) : Prop where
  len : X.length = n
  plen : p.length = n
  ppos : ∀ x ∈ p, 0 < x
  rows : ∀ r ∈ X, r.2.length = n ∧ Tern r.2 ∧ dot p r.2 = 0 ∧ 0 < r.1
  zero : ∀ k, S (fun r : Row => at' k r.2) (X.map (·.1)) X = 0
  cls : ∀ w, w.length = n → Tern w → dot p w = 0 →
    (∀ x ∈ w, x = 0) ∨ ∃ r ∈ X, w = r.2 ∨ w = neg r.2
  ind : ∀ c : List Int, c.length = X.length → (∀ k, S (fun r : Row => at' k r.2) c X = 0) →
    ∃ s : Int, c = X.map fun r => s * r.1

def cnt (c : List Int) : Nat := (c.filter fun x => x ≠ 0).length
theorem cnt_cons (x : Int) (c : List Int) : cnt (x::c) = (if x = 0 then 0 else 1) + cnt c := by
  unfold cnt; by_cases h : x = 0
  · simp [h]
  · simp [h]; omega

theorem add_at {X : List Row} {t : Row} (ht : t ∈ X) (k : Int) (hk : 0 < k) :
    ∀ c : List Int, c.length = X.length → (∀ x ∈ c, 0 ≤ x) →
    ∃ c' : List Int, c'.length = X.length ∧ (∀ x ∈ c', 0 ≤ x) ∧ (∃ x ∈ c', 0 < x) ∧ cnt c' ≤ cnt c + 1 ∧
      ∀ f : Row → Int, S f c' X = S f c X + k * f t := by
  induction X with
  | nil => simp at ht
  | cons r X ih =>
    intro c hc hp
    match c, hc with
    | x::c, hc =>
      have hx : 0 ≤ x := hp x (by simp)
      rcases List.mem_cons.mp ht with e|e
      · refine ⟨(x+k)::c, by simpa using hc, ?_, ⟨x+k, by simp, by omega⟩, ?_, ?_⟩
        · intro y hy
          rcases List.mem_cons.mp hy with h|h
          · omega
          · exact hp y (by simp [h])
        · rw [cnt_cons,cnt_cons]; split <;> split <;> omega
        · intro f; subst e; simp only [S]; grind
      · obtain ⟨c',h1,h2,⟨z,hz,hz'⟩,h4,h5⟩ := ih e c (by simpa using hc) (fun y hy => hp y (by simp [hy]))
        refine ⟨x::c', by simp [h1], ?_, ⟨z, by simp [hz], hz'⟩, ?_, ?_⟩
        · intro y hy
          rcases List.mem_cons.mp hy with h|h
          · omega
          · exact h2 y h
        · rw [cnt_cons,cnt_cons]; omega
        · intro f; simp only [S,h5 f]; omega

def ts (f : L → Int) (l : List Row) : Int := (l.map fun t => t.1 * f t.2).sum

theorem collect {X : List Row} (l : List Row) (h : ∀ t ∈ l, 0 < t.1 ∧ ∃ r ∈ X, t.2 = r.2) :
    ∃ c : List Int, c.length = X.length ∧ (∀ x ∈ c, 0 ≤ x) ∧ (l ≠ [] → ∃ x ∈ c, 0 < x) ∧ cnt c ≤ l.length ∧
      ∀ f : L → Int, S (fun r : Row => f r.2) c X = ts f l := by
  induction l with
  | nil =>
    refine ⟨X.map fun _ => 0, by simp, ?_, by simp, ?_, ?_⟩
    · intro x hx; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx; exact Int.le_refl _
    · induction X with
      | nil => simp [cnt]
      | cons r X ih => rw [List.map_cons,cnt_cons]; simpa using ih (by simp)
    · intro f
      simp only [ts,List.map_nil,List.sum_nil]
      clear h
      induction X with
      | nil => rfl
      | cons r X ih => simp only [List.map_cons,S,ih]; omega
  | cons t l ih =>
    obtain ⟨c,h1,h2,_,h4,h5⟩ := ih (fun t ht => h t (by simp [ht]))
    obtain ⟨hk,r,hr,e⟩ := h t (by simp)
    obtain ⟨c',g1,g2,g3,g4,g5⟩ := add_at hr t.1 hk c h1 h2
    refine ⟨c',g1,g2,fun _ => g3,by simp only [List.length_cons]; omega,?_⟩
    intro f
    rw [g5 (fun r => f r.2),h5 f]
    simp only [ts,List.map_cons,List.sum_cons,e]; omega

theorem cnt_full (c : List Int) (h : ∀ x ∈ c, x ≠ 0) : cnt c = c.length := by
  induction c with
  | nil => rfl
  | cons x c ih =>
    rw [cnt_cons,ih (fun y hy => h y (by simp [hy])),if_neg (h x (by simp))]; simp; omega

variable {n : Nat} {p : L} {X : List Row}
/-- a positive cancellation among the rows uses at least `n` of them -/
theorem Ext.long (E : Ext n p X) (l : List Row) (hl : l ≠ [])
    (h : ∀ t ∈ l, 0 < t.1 ∧ ∃ r ∈ X, t.2 = r.2) (hz : ∀ k, ts (at' k) l = 0) : n ≤ l.length := by
  obtain ⟨c,h1,h2,h3,h4,h5⟩ := collect l h
  obtain ⟨s,hs⟩ := E.ind c h1 (fun k => by rw [h5 (at' k)]; exact hz k)
  obtain ⟨x,hx,hx'⟩ := h3 hl
  have sp : 0 < s := by
    rw [hs] at hx
    obtain ⟨r,hr,e⟩ := List.mem_map.mp hx
    have hr1 := (E.rows r hr).2.2.2
    rcases Int.lt_or_le 0 s with g|g
    · exact g
    · have := Int.mul_nonpos_of_nonpos_of_nonneg g (Int.le_of_lt hr1)
      omega
  have : ∀ x ∈ c, x ≠ 0 := by
    intro x hx
    rw [hs] at hx
    obtain ⟨r,hr,e⟩ := List.mem_map.mp hx
    have := Int.mul_pos sp (E.rows r hr).2.2.2
    omega
  rw [cnt_full c this,h1,E.len] at h4
  exact h4

/-- difference vector of two events -/
def chi : {n : Nat} → Ev n → Ev n → L
  | 0, _, _ => []
  | _+1, A, B => (b2i (A 0) - b2i (B 0)) :: chi (fun i => A i.succ) (fun i => B i.succ)
theorem chi_len : ∀ {n : Nat} (A B : Ev n), (chi A B).length = n
  | 0, _, _ => rfl
  | n+1, A, B => by simp [chi,chi_len]
theorem chi_tern : ∀ {n : Nat} (A B : Ev n), Tern (chi A B)
  | 0, _, _ => by simp [chi,Tern]
  | n+1, A, B => by
    intro x hx
    rcases List.mem_cons.mp hx with h|h
    · subst h; unfold b2i; split <;> split <;> omega
    · exact chi_tern _ _ x h
theorem chi_at : ∀ {n : Nat} (A B : Ev n) (i : Fin n), at' i.1 (chi A B) = b2i (A i) - b2i (B i)
  | n+1, A, B, ⟨0,_⟩ => rfl
  | n+1, A, B, ⟨i+1,h⟩ => chi_at (fun i => A i.succ) (fun i => B i.succ) ⟨i,Nat.lt_of_succ_lt_succ h⟩
theorem chi_out {n : Nat} (A B : Ev n) (k : Nat) (h : n ≤ k) : at' k (chi A B) = 0 := by
  have := chi_len A B
  simp [at',List.getD,List.getElem?_eq_none (by omega : (chi A B).length ≤ k)]
theorem chi_neg : ∀ {n : Nat} (A B : Ev n), chi B A = neg (chi A B)
  | 0, _, _ => rfl
  | n+1, A, B => by
    simp only [chi,neg,List.map_cons,chi_neg (fun i => A i.succ) (fun i => B i.succ)]
    congr 1; omega
theorem chi_zero : ∀ {n : Nat} (A B : Ev n), (∀ x ∈ chi A B, x = 0) → A = B
  | 0, _, _, _ => funext fun i => i.elim0
  | n+1, A, B, h => by
    have h0 := h _ (List.mem_cons_self)
    have h1 := chi_zero _ _ (fun x hx => h x (List.mem_cons_of_mem _ hx))
    funext i
    refine Fin.cases ?_ (fun i => congrFun h1 i) i
    revert h0; unfold b2i; cases A 0 <;> cases B 0 <;> simp
theorem wt_chi : ∀ {n : Nat} (p : Fin n → Int) (A B : Ev n),
    dot (List.ofFn p) (chi A B) = wt p A - wt p B
  | 0, _, _, _ => rfl
  | n+1, p, A, B => by
    rw [List.ofFn_succ]
    simp only [chi,dot,wt,wt_chi]; grind
theorem at_neg (k : Nat) (w : L) : at' k (neg w) = - at' k w := by
  unfold at' neg
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[k]? <;> simp
theorem chi_split : ∀ {n : Nat} (w : L), w.length = n → Tern w → ∃ A B : Ev n, chi A B = w
  | 0, w, h, _ => ⟨fun _ => false,fun _ => false,(List.eq_nil_of_length_eq_zero h).symm⟩
  | n+1, x::w, h, t => by
    obtain ⟨A,B,e⟩ := chi_split (n := n) w (by simpa using h) (fun y hy => t y (by simp [hy]))
    refine ⟨fun i => Fin.cases (decide (x = 1)) A i,fun i => Fin.cases (decide (x = -1)) B i,?_⟩
    show (b2i (decide (x = 1)) - b2i (decide (x = -1))) :: chi A B = x::w
    rw [e]; congr 1
    rcases t x (by simp) with h|h|h <;> subst h <;> decide
theorem ext_at {v w : L} (h : v.length = w.length) (e : ∀ k, at' k v = at' k w) : v = w := by
  apply List.ext_getElem h
  intro i h1 h2
  have := e i
  simpa [at',List.getD_eq_getElem?_getD,h1,h2] using this
theorem at_all {w : L} (h : ∀ x ∈ w, x = 0) (k : Nat) : at' k w = 0 := by
  unfold at'
  rw [List.getD_eq_getElem?_getD]
  cases g : w[k]? with
  | none => rfl
  | some x => exact h x (List.mem_of_getElem? g)

/-- the order attached to an extremal circuit -/
def Ord (n : Nat) (p : L) (X : List Row) (A B : Ev n) : Prop :=
  0 < dot p (chi A B) ∨ ∃ r ∈ X, chi A B = r.2

theorem pf (h : p.length = n) : ∃ P : Fin n → Int, List.ofFn P = p := by
  subst h; exact ⟨fun i => p[i], by simp⟩
theorem wt_pos : ∀ {n : Nat} (P : Fin n → Int) (A : Ev n), (∀ i, 0 < P i) → 0 ≤ wt P A ∧ (0 = wt P A → A = fun _ => false)
  | 0, _, _, _ => ⟨Int.le_refl _,fun _ => funext fun i => i.elim0⟩
  | n+1, P, A, h => by
    obtain ⟨h1,h2⟩ := wt_pos (fun i => P i.succ) (fun i => A i.succ) (fun i => h _)
    have h0 := h 0
    unfold wt
    cases a : A 0
    · simp only [b2i]; simp
      refine ⟨h1,fun e => ?_⟩
      have := h2 e
      funext i
      exact Fin.cases a (fun i => congrFun this i) i
    · simp only [b2i]; simp
      exact ⟨by omega,fun e => by omega⟩
theorem wt_empty : ∀ {n : Nat} (P : Fin n → Int), wt P (fun _ => false) = 0
  | 0, _ => rfl
  | n+1, P => by unfold wt; rw [wt_empty]; simp [b2i]
theorem chi_common : ∀ {n : Nat} (A B C : Ev n), (∀ i, ¬(A i = true ∧ C i = true)) →
    (∀ i, ¬(B i = true ∧ C i = true)) → chi (fun i => A i || C i) (fun i => B i || C i) = chi A B
  | 0, _, _, _, _, _ => rfl
  | n+1, A, B, C, h, g => by
    have := chi_common (fun i => A i.succ) (fun i => B i.succ) (fun i => C i.succ) (fun i => h _) (fun i => g _)
    simp only [chi,this]
    congr 1
    have h := h 0; have g := g 0
    revert h g; cases A 0 <;> cases B 0 <;> cases C 0 <;> simp [b2i]

theorem Ext.dotAdd (E : Ext n p X) (A B C : Ev n) :
    dot p (chi A C) = dot p (chi A B) + dot p (chi B C) := by
  obtain ⟨P,rfl⟩ := pf E.plen
  simp only [wt_chi]; omega
theorem chi_add_at (A B C : Ev n) (k : Nat) : at' k (chi A C) = at' k (chi A B) + at' k (chi B C) := by
  by_cases h : k < n
  · rw [chi_at A C ⟨k,h⟩,chi_at A B ⟨k,h⟩,chi_at B C ⟨k,h⟩]; omega
  · rw [chi_out _ _ _ (by omega),chi_out _ _ _ (by omega),chi_out _ _ _ (by omega)]; rfl

theorem Ext.comparative (E : Ext n p X) (hn : 4 ≤ n) : Comparative (Ord n p X) where
  asymm := by
    intro A B h h'
    unfold Ord at h h'
    rw [chi_neg A B,dot_neg] at h'
    rcases h with h|⟨r,hr,e⟩ <;> rcases h' with h'|⟨r',hr',e'⟩
    · omega
    · have := (E.rows _ hr').2.2.1; rw [← e',dot_neg] at this; omega
    · have := (E.rows _ hr).2.2.1; rw [← e] at this; omega
    · have := E.long [(1,r.2),(1,r'.2)] (by simp) (by
        intro t ht; simp at ht; rcases ht with rfl|rfl
        · exact ⟨Int.one_pos,r,hr,rfl⟩
        · exact ⟨Int.one_pos,r',hr',rfl⟩) (by
        intro k; simp only [ts,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        rw [← e,← e',at_neg]; omega)
      simp at this; omega
  trans := by
    intro A B C h h'
    unfold Ord at *
    have d := E.dotAdd A B C
    have nn : ∀ A B : Ev n, (0 < dot p (chi A B) ∨ ∃ r ∈ X, chi A B = r.2) → 0 ≤ dot p (chi A B) := by
      rintro A B (h|⟨r,hr,e⟩)
      · omega
      · rw [e,(E.rows _ hr).2.2.1]; omega
    have n1 := nn _ _ h; have n2 := nn _ _ h'
    rcases h with h|⟨r,hr,e⟩
    · left; omega
    rcases h' with h'|⟨r',hr',e'⟩
    · left; omega
    right
    have z : dot p (chi A C) = 0 := by
      rw [d,e,e',(E.rows _ hr).2.2.1,(E.rows _ hr').2.2.1]; rfl
    rcases E.cls _ (chi_len A C) (chi_tern A C) z with g|⟨q,hq,g|g⟩
    · exfalso
      have := E.long [(1,r.2),(1,r'.2)] (by simp) (by
        intro t ht; simp at ht; rcases ht with rfl|rfl
        · exact ⟨Int.one_pos,r,hr,rfl⟩
        · exact ⟨Int.one_pos,r',hr',rfl⟩) (by
        intro k; simp only [ts,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have := chi_add_at A B C k
        rw [at_all g k] at this
        rw [← e,← e']; omega)
      simp at this; omega
    · exact ⟨q,hq,g⟩
    · exfalso
      have := E.long [(1,r.2),(1,r'.2),(1,q.2)] (by simp) (by
        intro t ht; simp at ht; rcases ht with rfl|rfl|rfl
        · exact ⟨Int.one_pos,r,hr,rfl⟩
        · exact ⟨Int.one_pos,r',hr',rfl⟩
        · exact ⟨Int.one_pos,q,hq,rfl⟩) (by
        intro k; simp only [ts,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
        have := chi_add_at A B C k
        rw [g,at_neg] at this
        rw [← e,← e']; omega)
      simp at this; omega
  total := by
    intro A B h
    unfold Ord
    rw [chi_neg A B,dot_neg]
    by_cases h1 : 0 < dot p (chi A B)
    · exact Or.inl (Or.inl h1)
    by_cases h2 : dot p (chi A B) < 0
    · exact Or.inr (Or.inl (by omega))
    rcases E.cls _ (chi_len A B) (chi_tern A B) (by omega) with g|⟨q,hq,g|g⟩
    · exact absurd (chi_zero A B g) h
    · exact Or.inl (Or.inr ⟨q,hq,g⟩)
    · refine Or.inr (Or.inr ⟨q,hq,?_⟩)
      rw [g]; unfold neg; rw [List.map_map]; exact (List.map_congr_left (fun x _ => by simp)).trans (List.map_id _)
  positive := by
    intro A h
    left
    obtain ⟨P,rfl⟩ := pf E.plen
    rw [wt_chi,wt_empty]
    obtain ⟨h1,h2⟩ := wt_pos P A (fun i => E.ppos _ (by simp))
    have : 0 ≠ wt P A := fun e => h (h2 e)
    omega
  common := by
    intro A B C h g
    unfold Ord
    rw [chi_common A B C h g]

theorem Ext.weak (E : Ext n p X) {A B : Ev n} (h : Ord n p X A B) : 0 ≤ dot p (chi A B) := by
  rcases h with h|⟨r,hr,e⟩
  · omega
  · rw [e,(E.rows _ hr).2.2.1]; omega
theorem Ext.almost (E : Ext n p X) (hn : 4 ≤ n) : Almost (Ord n p X) := by
  obtain ⟨P,rfl⟩ := pf E.plen
  refine ⟨P,fun i => Int.le_of_lt (E.ppos _ (by simp)),⟨⟨0,by omega⟩,E.ppos _ (by simp)⟩,?_⟩
  intro A B h
  have := E.weak h
  rw [wt_chi] at this; omega

theorem S_dot (c : List Int) (Y : List Row) (q : L) (N : Nat) (hq : q.length = N) (hY : ∀ r ∈ Y, r.2.length = N)
    (h : ∀ k, S (fun r : Row => at' k r.2) c Y = 0) : S (fun r : Row => dot q r.2) c Y = 0 := by
  induction q generalizing N Y with
  | nil =>
    clear h hY
    induction Y generalizing c with
    | nil => cases c <;> rfl
    | cons r Y ih => cases c with
      | nil => rfl
      | cons x c => simp only [S,ih]; simp [dot]
  | cons a q ih =>
    cases N with
    | zero => simp at hq
    | succ N =>
      have step : ∀ (c : List Int) (Y : List Row), (∀ r ∈ Y, r.2.length = N+1) →
          (∀ k, S (fun r : Row => at' k r.2) c (Y.map fun r => (r.1,r.2.tail)) = S (fun r : Row => at' (k+1) r.2) c Y) ∧
          S (fun r : Row => dot (a::q) r.2) c Y = a * S (fun r : Row => at' 0 r.2) c Y +
            S (fun r : Row => dot q r.2) c (Y.map fun r => (r.1,r.2.tail)) := by
        intro c Y
        induction Y generalizing c with
        | nil => intro _; cases c <;> simp [S]
        | cons r Y ih2 =>
          intro hY
          cases c with
          | nil => simp [S]
          | cons x c =>
            obtain ⟨i1,i2⟩ := ih2 c (fun r hr => hY r (by simp [hr]))
            obtain ⟨r1,w⟩ := r
            cases w with
            | nil => have := hY (r1,[]) (by simp); simp at this
            | cons y w =>
              constructor
              · intro k; simp only [List.map_cons,S,i1 k,List.tail_cons]; simp [at']
              · simp only [List.map_cons,S,i2,List.tail_cons,dot]; simp only [at',List.getD_cons_zero]; grind
      obtain ⟨s1,s2⟩ := step c Y hY
      rw [s2,h 0,ih (Y.map fun r => (r.1,r.2.tail)) N (by simpa using hq) (by
        intro r hr; obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr; have := hY t ht; simp [this])
        (fun k => by rw [s1 k]; exact h (k+1))]
      simp
theorem S_pos (f : Row → Int) : ∀ Y : List Row, Y ≠ [] → (∀ r ∈ Y, 0 < r.1 ∧ 0 < f r) → 0 < S f (Y.map (·.1)) Y
  | [], h, _ => absurd rfl h
  | [r], _, h => by have := h r (by simp); simp only [List.map_cons,S,List.map_nil]; have := Int.mul_pos this.1 this.2; omega
  | r::s::Y, _, h => by
    have := h r (by simp)
    have t := S_pos f (s::Y) (by simp) (fun r hr => h r (by simp [List.mem_cons.mp hr]))
    have := Int.mul_pos this.1 this.2
    rw [List.map_cons]; unfold S; omega

theorem Ext.notRep (E : Ext n p X) (hn : 4 ≤ n) : ¬ Representable (Ord n p X) := by
  rintro ⟨q,_,hq⟩
  have h1 : ∀ r ∈ X, 0 < dot (List.ofFn q) r.2 := by
    intro r hr
    obtain ⟨A,B,e⟩ := chi_split r.2 (E.rows r hr).1 (E.rows r hr).2.1
    have := (hq A B).mp (Or.inr ⟨r,hr,e⟩)
    rw [← e,wt_chi]; omega
  have h2 := S_pos (fun r => dot (List.ofFn q) r.2) X (by intro h; have := E.len; simp [h] at this; omega)
    (fun r hr => ⟨(E.rows r hr).2.2.2,h1 r hr⟩)
  have h3 := S_dot (X.map (·.1)) X (List.ofFn q) n (by simp) (fun r hr => (E.rows r hr).1) E.zero
  omega

theorem dot_ts (q : L) (N : Nat) (hq : q.length = N) (l : List Row) (h : ∀ r ∈ l, r.2.length = N)
    (hz : ∀ k, ts (at' k) l = 0) : ts (dot q) l = 0 := by
  have e : ∀ (f : L → Int) (l : List Row), ts f l = S (fun r : Row => f r.2) (l.map (·.1)) l := by
    intro f l
    induction l with
    | nil => rfl
    | cons r l ih => simp only [ts,List.map_cons,List.sum_cons,S] at ih ⊢; rw [ih]
  rw [e]; exact S_dot _ _ _ N hq h (fun k => by rw [← e]; exact hz k)
theorem ts_zero (f : L → Int) : ∀ l : List Row, (∀ r ∈ l, 0 < r.1 ∧ 0 ≤ f r.2) → 0 ≤ ts f l ∧
    (ts f l = 0 → ∀ r ∈ l, f r.2 = 0)
  | [], _ => ⟨by simp [ts],by simp⟩
  | r::l, h => by
    obtain ⟨h1,h2⟩ := ts_zero f l (fun r hr => h r (by simp [hr]))
    obtain ⟨g1,g2⟩ := h r (by simp)
    have m := Int.mul_nonneg (Int.le_of_lt g1) g2
    have e : ts f (r::l) = r.1 * f r.2 + ts f l := by simp [ts]
    rw [e]
    refine ⟨by omega,fun z s hs => ?_⟩
    rcases List.mem_cons.mp hs with rfl|hs
    · have : s.1 * f s.2 = 0 := by omega
      rcases Int.mul_eq_zero.mp this with h|h
      · omega
      · exact h
    · exact h2 (by omega) s hs

theorem sum_zero {α : Type} : ∀ l : List α, (l.map fun _ => (0:Int)).sum = 0
  | [] => rfl
  | _::l => by simp [sum_zero l]

theorem Ext.noCancel (E : Ext n p X) (m : Nat) (h1 : 1 ≤ m) (h2 : m < n) : ¬ Cancel (Ord n p X) m := by
  rintro ⟨l,hl,_,hr,hz⟩
  let l' : List Row := l.map fun t => ((t.2:Int),chi t.1.1 t.1.2)
  have z : ∀ k, ts (at' k) l' = 0 := by
    intro k
    by_cases hk : k < n
    · have := hz ⟨k,hk⟩
      unfold total at this
      rw [← this]; simp only [ts,l',List.map_map]
      congr 1; apply List.map_congr_left
      intro t _; simp only [Function.comp,chi_at _ _ ⟨k,hk⟩]
    · simp only [ts,l',List.map_map]
      have : (l.map ((fun t : Row => t.1 * at' k t.2) ∘ fun t : Cmp n => ((t.2:Int),chi t.1.1 t.1.2))) = l.map fun _ => 0 := by
        apply List.map_congr_left
        intro t _; simp [chi_out t.1.1 t.1.2 k (by omega)]
      rw [this]; exact sum_zero l
  have d0 := dot_ts p n E.plen l' (by
    intro r hr'; obtain ⟨t,_,rfl⟩ := List.mem_map.mp hr'; exact chi_len _ _) z
  have ties := (ts_zero (dot p) l' (by
    intro r hr'; obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr'
    exact ⟨by have := (hr t ht).2; simp only; omega,E.weak (hr t ht).1⟩)).2 d0
  have := E.long l' (by intro h; have := congrArg List.length h; simp [l'] at this; simp [this] at hl; omega) (by
    intro r hr'
    have t0 := ties r hr'
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr'
    refine ⟨by have := (hr t ht).2; simp only; omega,?_⟩
    rcases (hr t ht).1 with h|h
    · simp only at t0; omega
    · exact h) z
  simp only [l',List.length_map] at this
  omega

/-- an extremal circuit on `n` atoms gives the two lower bounds at `n` -/
theorem Ext.lower (E : Ext n p X) (hn : 4 ≤ n) (k : Nat) (hk : k < n) :
    ¬ Suff n k (fun R => Almost R) ∧ ¬ Suff n k (fun _ => True) :=
  ⟨fun h => E.notRep hn (h _ (E.comparative hn) (E.almost hn) (fun m h4 hm => E.noCancel m (by omega) (by omega))),
   fun h => E.notRep hn (h _ (E.comparative hn) trivial (fun m h4 hm => E.noCancel m (by omega) (by omega)))⟩
end PFN
