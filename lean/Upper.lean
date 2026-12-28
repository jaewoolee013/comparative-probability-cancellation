import Defs
import Lin
set_option linter.unusedVariables false
set_option linter.deprecated false
/-! The classical upper bounds `f(n) ≤ n+1` (Kraft-Pratt-Seidenberg) and `g(n) ≤ n` (Conder-Slinko),
for every `n`, with the fact that cancellations of width at most three never occur. -/
namespace PFN
open F7.Lin
variable {n : Nat} {R : Ev n → Ev n → Prop}
/-- difference vector as a function on `Nat` -/
def df (A B : Ev n) : Fn := fun k => if h : k < n then b2i (A ⟨k,h⟩) - b2i (B ⟨k,h⟩) else 0
theorem df_at (A B : Ev n) (i : Fin n) : df A B i.1 = b2i (A i) - b2i (B i) := by simp [df]
theorem b2i_cases (b : Bool) : (b = true ∧ b2i b = 1) ∨ (b = false ∧ b2i b = 0) := by cases b <;> simp [b2i]
theorem ev_ext {A B : Ev n} (h : ∀ i, b2i (A i) = b2i (B i)) : A = B := by
  funext i; have := h i; revert this; cases A i <;> cases B i <;> simp [b2i]
theorem df_eq {A B : Ev n} (h : ∀ k, df A B k = 0) : A = B :=
  ev_ext fun i => by have := h i.1; rw [df_at] at this; omega
theorem irr (c : Comparative R) (A : Ev n) : ¬ R A A := fun h => c.asymm _ _ h h
/-- the comparison depends only on the difference vector -/
theorem R_df (c : Comparative R) {A B A' B' : Ev n} (h : ∀ k, df A B k = df A' B' k) (r : R A B) : R A' B' := by
  have key : ∀ A B : Ev n, R (fun i => A i && !B i) (fun i => B i && !A i) ↔ R A B := by
    intro A B
    have := c.common (fun i => A i && !B i) (fun i => B i && !A i) (fun i => A i && B i)
      (fun i => by cases A i <;> cases B i <;> simp) (fun i => by cases A i <;> cases B i <;> simp)
    rw [← this]
    have e1 : (fun i => (A i && !B i) || (A i && B i)) = A := by funext i; cases A i <;> cases B i <;> rfl
    have e2 : (fun i => (B i && !A i) || (A i && B i)) = B := by funext i; cases A i <;> cases B i <;> rfl
    rw [e1,e2]
  rw [← key] at r ⊢
  have e : ∀ i, (A i && !B i) = (A' i && !B' i) ∧ (B i && !A i) = (B' i && !A' i) := by
    intro i
    have := h i.1
    rw [df_at,df_at] at this
    revert this
    cases A i <;> cases B i <;> cases A' i <;> cases B' i <;> simp [b2i]
  rw [show (fun i => A' i && !B' i) = fun i => A i && !B i from funext fun i => (e i).1.symm,
    show (fun i => B' i && !A' i) = fun i => B i && !A i from funext fun i => (e i).2.symm]
  exact r
/-- the cone of difference vectors -/
def P (R : Ev n → Ev n → Prop) (v : Fn) : Prop := ∃ A B, R A B ∧ ∀ k, v k = df A B k
theorem P_small {v : Fn} (h : P R v) (k : Nat) : (v k = -1 ∨ v k = 0 ∨ v k = 1) ∧ (n ≤ k → v k = 0) := by
  obtain ⟨A,B,_,e⟩ := h
  rw [e k]; unfold df; split
  · refine ⟨?_,by omega⟩
    rcases b2i_cases (A ⟨k,by assumption⟩) with ⟨_,h⟩|⟨_,h⟩ <;> rcases b2i_cases (B ⟨k,by assumption⟩) with ⟨_,h'⟩|⟨_,h'⟩ <;> omega
  · simp
theorem P_opp (c : Comparative R) {v w : Fn} (h : P R v) (h' : P R w) (e : ∀ k, v k + w k = 0) : False := by
  obtain ⟨A,B,r,e1⟩ := h
  obtain ⟨C,D,r',e2⟩ := h'
  refine c.asymm _ _ r (R_df c (fun k => ?_) r')
  have a := e k; rw [e1,e2] at a
  have : df B A k = - df A B k := by unfold df; split <;> omega
  omega
theorem P_add (c : Comparative R) {v w s : Fn} (h : P R v) (h' : P R w) (e : ∀ k, s k = v k + w k)
    (t : ∀ k, s k = -1 ∨ s k = 0 ∨ s k = 1) : P R s := by
  obtain ⟨A,B,r,e1⟩ := h
  obtain ⟨C,D,r',e2⟩ := h'
  let M : Ev n := fun i => decide (v i.1 = -1 ∨ (v i.1 = 0 ∧ w i.1 = 1))
  let E : Ev n := fun i => decide (v i.1 = 1 ∨ (v i.1 = 0 ∧ w i.1 = 1))
  let F : Ev n := fun i => decide ((v i.1 = -1 ∧ w i.1 = 0) ∨ (w i.1 = -1))
  have pt : ∀ i : Fin n, b2i (E i) - b2i (M i) = v i.1 ∧ b2i (M i) - b2i (F i) = w i.1 := by
    intro i
    have a := (P_small ⟨A,B,r,e1⟩ i.1).1
    have b := (P_small ⟨C,D,r',e2⟩ i.1).1
    have d := t i.1; rw [e] at d
    simp only [E,M,F]
    rcases a with a|a|a <;> rcases b with b|b|b <;> rw [a,b] at d ⊢ <;> first | (exfalso; omega) | decide
  have r1 : R E M := R_df c (fun k => by
    by_cases hk : k < n
    · rw [df_at E M ⟨k,hk⟩,(pt ⟨k,hk⟩).1,e1]
    · rw [← e1,(P_small ⟨A,B,r,e1⟩ k).2 (by omega)]; simp [df,hk]) r
  have r2 : R M F := R_df c (fun k => by
    by_cases hk : k < n
    · rw [df_at M F ⟨k,hk⟩,(pt ⟨k,hk⟩).2,e2]
    · rw [← e2,(P_small ⟨C,D,r',e2⟩ k).2 (by omega)]; simp [df,hk]) r'
  refine ⟨E,F,c.trans _ _ _ r1 r2,fun k => ?_⟩
  by_cases hk : k < n
  · rw [df_at E F ⟨k,hk⟩,e]; have := pt ⟨k,hk⟩; simp only at this; omega
  · rw [e,(P_small ⟨A,B,r,e1⟩ k).2 (by omega),(P_small ⟨C,D,r',e2⟩ k).2 (by omega)]; simp [df,hk]

def Sml (x : Int) : Prop := x = -1 ∨ x = 0 ∨ x = 1
theorem tri {a b c : Nat} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (∀ x y z : Int, Sml x → Sml y → Sml z → a*x+b*y+c*z = 0 → x+y+z = 0) ∨
    (∀ x y z : Int, Sml x → Sml y → Sml z → a*x+b*y+c*z = 0 → 2*x+y+z = 0) ∨
    (∀ x y z : Int, Sml x → Sml y → Sml z → a*x+b*y+c*z = 0 → 2*y+x+z = 0) ∨
    (∀ x y z : Int, Sml x → Sml y → Sml z → a*x+b*y+c*z = 0 → 2*z+x+y = 0) ∨
    (∀ x y z : Int, Sml x → Sml y → Sml z → a*x+b*y+c*z = 0 → x+y = 0) ∨
    (∀ x y z : Int, Sml x → Sml y → Sml z → a*x+b*y+c*z = 0 → x+z = 0) ∨
    (∀ x y z : Int, Sml x → Sml y → Sml z → a*x+b*y+c*z = 0 → y+z = 0) := by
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
theorem no1 (c : Comparative R) {u : Fn} (h : P R u) (e : ∀ k, u k = 0) : False :=
  P_opp c h h (fun k => by rw [e k]; rfl)
theorem no3 (c : Comparative R) {u v w : Fn} (hu : P R u) (hv : P R v) (hw : P R w) (e : ∀ k, u k + v k + w k = 0) : False := by
  refine P_opp c (P_add c (s := fun k => u k + v k) hu hv (fun _ => rfl) (fun k => ?_)) hw (fun k => e k)
  have := (P_small hw k).1; have := e k; omega
theorem no2 (c : Comparative R) {u v w : Fn} (hu : P R u) (hv : P R v) (hw : P R w) (e : ∀ k, 2 * u k + v k + w k = 0) : False := by
  have p1 := P_add c (s := fun k => u k + v k) hu hv (fun _ => rfl) (fun k => by
    have := (P_small hu k).1; have := (P_small hv k).1; have := (P_small hw k).1; have := e k; omega)
  have p2 := P_add c (s := fun k => u k + w k) hu hw (fun _ => rfl) (fun k => by
    have := (P_small hu k).1; have := (P_small hv k).1; have := (P_small hw k).1; have := e k; omega)
  exact P_opp c p1 p2 (fun k => by have := e k; omega)
/-- cancellations with one, two or three vectors do not occur -/
theorem noThree (c : Comparative R) (l : List (Fn × Nat)) (h0 : l ≠ []) (h3 : l.length ≤ 3)
    (h : ∀ t ∈ l, P R t.1 ∧ 0 < t.2) (z : ∀ k, lc l k = 0) : False := by
  match l, h0, h3 with
  | [(u,a)], _, _ =>
    obtain ⟨p,q⟩ := h (u,a) (by simp)
    refine no1 c p (fun k => ?_)
    have := z k; simp only [lc] at this
    rcases Int.mul_eq_zero.mp (show (a:Int) * u k = 0 by omega) with h|h
    · simp only at q; omega
    · exact h
  | [(u,a),(v,b)], _, _ =>
    obtain ⟨p,q⟩ := h (u,a) (by simp)
    obtain ⟨p',q'⟩ := h (v,b) (by simp)
    simp only at p p' q q'
    refine P_opp c p p' (fun k => ?_)
    have := z k; simp only [lc] at this
    rcases (P_small p k).1 with h|h|h <;> rcases (P_small p' k).1 with h'|h'|h' <;> rw [h,h'] at this ⊢ <;> omega
  | [(u,a),(v,b),(w,d)], _, _ =>
    obtain ⟨p,q⟩ := h (u,a) (by simp)
    obtain ⟨p',q'⟩ := h (v,b) (by simp)
    obtain ⟨p'',q''⟩ := h (w,d) (by simp)
    simp only at p p' p'' q q' q''
    have Z : ∀ k, (a:Int) * u k + b * v k + d * w k = 0 := fun k => by have := z k; simp only [lc] at this; omega
    have s := fun k => (P_small p k).1; have s' := fun k => (P_small p' k).1; have s'' := fun k => (P_small p'' k).1
    rcases tri q q' q'' with t|t|t|t|t|t|t
    · exact no3 c p p' p'' (fun k => t _ _ _ (s k) (s' k) (s'' k) (Z k))
    · exact no2 c p p' p'' (fun k => t _ _ _ (s k) (s' k) (s'' k) (Z k))
    · exact no2 c p' p p'' (fun k => t _ _ _ (s k) (s' k) (s'' k) (Z k))
    · exact no2 c p'' p p' (fun k => t _ _ _ (s k) (s' k) (s'' k) (Z k))
    · exact P_opp c p p' (fun k => t _ _ _ (s k) (s' k) (s'' k) (Z k))
    · exact P_opp c p p'' (fun k => t _ _ _ (s k) (s' k) (s'' k) (Z k))
    · exact P_opp c p' p'' (fun k => t _ _ _ (s k) (s' k) (s'' k) (Z k))

/-- merge repeated vectors -/
theorem bump (a : Fn) (m : Nat) : ∀ l : List (Fn × Nat), a ∈ l.map (·.1) →
    ∃ l', l'.map (·.1) = l.map (·.1) ∧ (∀ k, lc l' k = m * a k + lc l k) ∧ ((∀ t ∈ l, 0 < t.2) → ∀ t ∈ l', 0 < t.2)
  | [], h => by simp at h
  | (b,x)::l, h => by
    by_cases e : a = b
    · refine ⟨(b,x+m)::l,rfl,fun k => ?_,fun hp t ht => ?_⟩
      · simp only [lc]; rw [e]; push_cast; grind
      · rcases List.mem_cons.mp ht with rfl|ht
        · have := hp (b,x) (by simp); simp only at this ⊢; omega
        · exact hp t (by simp [ht])
    · have h' : a ∈ l.map (·.1) := by
        rcases List.mem_cons.mp h with h|h
        · exact absurd h e
        · exact h
      obtain ⟨l',h1,h2,h3⟩ := bump a m l h'
      refine ⟨(b,x)::l',by simp [h1],fun k => ?_,fun hp t ht => ?_⟩
      · simp only [lc,h2 k]; omega
      · rcases List.mem_cons.mp ht with rfl|ht
        · exact hp _ (by simp)
        · exact h3 (fun t ht => hp t (by simp [ht])) t ht
theorem merge : ∀ l : List (Fn × Nat), (∀ t ∈ l, 0 < t.2) → ∃ l' : List (Fn × Nat), (l'.map (·.1)).Nodup ∧ l'.length ≤ l.length ∧
    (∀ a, a ∈ l'.map (·.1) ↔ a ∈ l.map (·.1)) ∧ (∀ t ∈ l', 0 < t.2) ∧ ∀ k, lc l' k = lc l k
  | [], _ => ⟨[],by simp,by simp,by simp,by simp,fun _ => rfl⟩
  | (a,m)::l, h => by
    obtain ⟨l',h1,h2,h3,h4,h5⟩ := merge l (fun t ht => h t (by simp [ht]))
    by_cases e : a ∈ l'.map (·.1)
    · obtain ⟨l'',g1,g2,g3⟩ := bump a m l' e
      refine ⟨l'',by rw [g1]; exact h1,?_,?_,g3 h4,fun k => by rw [g2,h5]; rfl⟩
      · have := congrArg List.length g1; simp only [List.length_map] at this; simp only [List.length_cons]; omega
      · intro b; rw [g1,h3,List.map_cons,List.mem_cons]
        exact ⟨Or.inr,fun h => h.elim (fun h => by rw [h]; exact (h3 a).mp e) id⟩
    · refine ⟨(a,m)::l',List.nodup_cons.mpr ⟨e,h1⟩,by simp only [List.length_cons]; omega,?_,?_,fun k => by simp only [lc,h5]⟩
      · intro b; simp only [List.map_cons,List.mem_cons,h3]
      · intro t ht; rcases List.mem_cons.mp ht with rfl|ht
        · exact h _ (by simp)
        · exact h4 t ht

theorem toCancel (c : Comparative R) (l : List (Fn × Nat)) (h0 : l ≠ []) (h : ∀ t ∈ l, P R t.1 ∧ 0 < t.2)
    (z : ∀ k, lc l k = 0) : ∃ m, 4 ≤ m ∧ m ≤ l.length ∧ Cancel R m := by
  obtain ⟨l',h1,h2,h3,h4,h5⟩ := merge l (fun t ht => (h t ht).2)
  have mem : ∀ t ∈ l', P R t.1 := by
    intro t ht
    obtain ⟨s,hs,e⟩ := List.mem_map.mp ((h3 t.1).mp (List.mem_map_of_mem ht))
    rw [← e]; exact (h s hs).1
  have ne : l' ≠ [] := by
    intro e; subst e
    cases l with
    | nil => exact h0 rfl
    | cons t l => have := (h3 t.1).mpr (by simp); simp at this
  refine ⟨l'.length,?_,h2,?_⟩
  · refine Classical.byContradiction fun g => ?_
    exact noThree c l' ne (by omega) (fun t ht => ⟨mem t ht,h4 t ht⟩) (fun k => by rw [h5,z])
  · clear h2 h3 ne h0 h
    have z' : ∀ k, lc l' k = 0 := fun k => by rw [h5,z]
    have build : ∀ l' : List (Fn × Nat), (l'.map (·.1)).Nodup → (∀ t ∈ l', P R t.1) → (∀ t ∈ l', 0 < t.2) →
        ∃ L : List (Cmp n), L.length = l'.length ∧ (L.map (·.1)).Nodup ∧ (∀ t ∈ L, R t.1.1 t.1.2 ∧ 0 < t.2) ∧
          (∀ t ∈ L, ∃ s ∈ l', ∀ k, s.1 k = df t.1.1 t.1.2 k) ∧ ∀ i : Fin n, total L i = lc l' i.1 := by
      intro l'
      induction l' with
      | nil => intro _ _ _; exact ⟨[],rfl,by simp,by simp,by simp,fun _ => rfl⟩
      | cons t l' ih =>
        intro nd mem pos
        obtain ⟨n1,n2⟩ := List.nodup_cons.mp nd
        obtain ⟨L,g1,g2,g3,g4,g5⟩ := ih n2 (fun s hs => mem s (by simp [hs])) (fun s hs => pos s (by simp [hs]))
        obtain ⟨A,B,r,e⟩ := mem t (by simp)
        refine ⟨((A,B),t.2)::L,by simp [g1],?_,?_,?_,?_⟩
        · refine List.nodup_cons.mpr ⟨fun hm => n1 ?_,g2⟩
          obtain ⟨s,hs,es⟩ := List.mem_map.mp hm
          obtain ⟨q,hq,eq⟩ := g4 s hs
          have : t.1 = q.1 := by funext k; rw [e,eq,es]
          show t.1 ∈ _
          rw [this]; exact List.mem_map_of_mem hq
        · intro s hs; rcases List.mem_cons.mp hs with rfl|hs
          · exact ⟨r,pos t (by simp)⟩
          · exact g3 s hs
        · intro s hs; rcases List.mem_cons.mp hs with rfl|hs
          · exact ⟨t,by simp,e⟩
          · obtain ⟨q,hq,eq⟩ := g4 s hs; exact ⟨q,by simp [hq],eq⟩
        · intro i
          have := g5 i
          unfold total at this ⊢
          simp only [List.map_cons,List.sum_cons,this,lc,e,df_at]
    obtain ⟨L,g1,g2,g3,_,g5⟩ := build l' h1 mem h4
    exact ⟨L,g1,g2,g3,fun i => by rw [g5,z']⟩

/-- all events -/
def evs : (n : Nat) → List (Ev n)
  | 0 => [fun i => i.elim0]
  | n+1 => (evs n).flatMap fun A => [fun i => Fin.cases true A i,fun i => Fin.cases false A i]
theorem mem_evs : ∀ {n : Nat} (A : Ev n), A ∈ evs n
  | 0, A => by rw [show A = fun i => i.elim0 from funext fun i => i.elim0]; simp [evs]
  | n+1, A => by
    refine List.mem_flatMap.mpr ⟨fun i => A i.succ,mem_evs _,?_⟩
    have : ∀ b, A 0 = b → A = fun i => Fin.cases b (fun i => A i.succ) i := by
      intro b h; funext i; exact Fin.cases h (fun i => rfl) i
    cases h : A 0
    · rw [List.mem_cons,List.mem_cons]; exact Or.inr (Or.inl (this _ h))
    · rw [List.mem_cons]; exact Or.inl (this _ h)
theorem wt_dt : ∀ {n : Nat} (q : Fn) (A B : Ev n) (s : Nat),
    dt (List.range' s n) q (fun k => if h : k - s < n then b2i (A ⟨k-s,h⟩) - b2i (B ⟨k-s,h⟩) else 0) =
      wt (fun i => q (s+i.1)) A - wt (fun i => q (s+i.1)) B
  | 0, q, A, B, s => rfl
  | n+1, q, A, B, s => by
    have ih := wt_dt q (fun i => A i.succ) (fun i => B i.succ) (s+1)
    rw [List.range'_succ]
    simp only [dt,wt]
    have e : ∀ i : Fin n, s + 1 + i.1 = s + i.succ.1 := fun i => by simp; omega
    simp only [e] at ih
    rw [show wt (fun i : Fin n => q (s + (i.succ).1)) (fun i => A i.succ) = wt (fun i : Fin n => q (s + (i.succ).1)) (fun i => B i.succ) + (wt (fun i : Fin n => q (s + (i.succ).1)) (fun i => A i.succ) - wt (fun i : Fin n => q (s + (i.succ).1)) (fun i => B i.succ)) by omega,← ih]
    have c : dt (List.range' (s+1) n) q (fun k => if h : k - s < n+1 then b2i (A ⟨k-s,h⟩) - b2i (B ⟨k-s,h⟩) else 0) =
        dt (List.range' (s+1) n) q (fun k => if h : k - (s+1) < n then b2i (A (Fin.succ ⟨k-(s+1),h⟩)) - b2i (B (Fin.succ ⟨k-(s+1),h⟩)) else 0) := by
      refine dt_congr (fun _ _ => rfl) (fun k hk => ?_)
      have := List.mem_range'_1.mp hk
      rw [dif_pos (by omega),dif_pos (by omega)]
      have : (⟨k-s,by omega⟩ : Fin (n+1)) = Fin.succ ⟨k-(s+1),by omega⟩ := by ext; simp; omega
      rw [this]
    rw [c]
    simp only [Nat.sub_self]
    rw [dif_pos (by omega)]
    simp only [Fin.val_zero,Nat.add_zero]
    rw [show (⟨0,by omega⟩ : Fin (n+1)) = 0 from rfl]
    grind
theorem wt_df (q : Fn) (A B : Ev n) : dt (List.range n) q (df A B) = wt (fun i => q i.1) A - wt (fun i => q i.1) B := by
  have := wt_dt q A B 0
  rw [← List.range_eq_range'] at this
  simp only [Nat.zero_add] at this
  rw [← this]; exact dt_congr (fun _ _ => rfl) (fun k _ => by simp [df])
theorem single (q : Fin n → Int) (i : Fin n) : wt q (fun j => decide (j = i)) = q i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    have e0 : ∀ (m : Nat) (q : Fin m → Int), wt q (fun _ => false) = 0 := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ih => intro q; unfold wt; rw [ih]; simp [b2i]
    unfold wt
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [show (fun j : Fin n => decide (j.succ = 0)) = fun _ => false from funext fun j => by simp [Fin.succ_ne_zero]]
      rw [e0]; simp [b2i]
    · rw [show (fun j : Fin n => decide (j.succ = i.succ)) = fun j => decide (j = i) from funext fun j => by simp [Fin.succ_inj]]
      rw [ih (fun i => q i.succ) i]; simp [b2i, (Fin.succ_ne_zero i).symm]
theorem empty_wt : ∀ {n : Nat} (q : Fin n → Int), wt q (fun _ => false) = 0
  | 0, _ => rfl
  | n+1, q => by unfold wt; rw [empty_wt]; simp [b2i]
/-- strict separation gives a representation -/
theorem rep_of (c : Comparative R) (q : Fin n → Int) (h : ∀ A B, R A B → wt q B < wt q A) : Representable R := by
  refine ⟨q,fun i => ?_,fun A B => ⟨h A B,fun g => ?_⟩⟩
  · have := h _ _ (c.positive (fun j => decide (j = i)) (fun e => by have := congrFun e i; simp at this))
    rw [single,empty_wt] at this; omega
  · rcases Classical.em (A = B) with rfl|ne
    · omega
    · rcases c.total A B ne with r|r
      · exact r
      · have := h _ _ r; omega

open Classical in
theorem pairs (Q : Ev n → Ev n → Prop) : ∃ A : List Fn, ∀ v, v ∈ A ↔ ∃ X Y, Q X Y ∧ v = df X Y := by
  refine ⟨((evs n).flatMap fun X => (evs n).map fun Y => (X,Y)).filter (fun t => decide (Q t.1 t.2)) |>.map fun t => df t.1 t.2,?_⟩
  intro v
  simp only [List.mem_map,List.mem_filter,List.mem_flatMap,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨X,Y⟩,⟨_,h⟩,rfl⟩; exact ⟨X,Y,h,rfl⟩
  · rintro ⟨X,Y,h,rfl⟩; exact ⟨(X,Y),⟨⟨X,mem_evs X,Y,mem_evs Y,rfl⟩,h⟩,rfl⟩
theorem lc_out (l : List (Fn × Nat)) (h : ∀ t ∈ l, P R t.1) (k : Nat) (hk : n ≤ k) : lc l k = 0 := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    simp only [lc]
    rw [ih (fun t ht => h t (by simp [ht])),(P_small (h t (by simp)) k).2 hk]; simp

theorem f_upper (n : Nat) : Suff n (n+1) (fun _ => True) := by
  intro R c _ hC
  obtain ⟨A,hA⟩ := pairs R
  rcases gordan (List.range n) List.nodup_range A with ⟨q,hq⟩|⟨l,h0,h1,h2,h3⟩
  · refine rep_of c (fun i => q i.1) (fun X Y r => ?_)
    have := hq _ ((hA _).mpr ⟨X,Y,r,rfl⟩)
    rw [wt_df] at this; omega
  · exfalso
    have m : ∀ t ∈ l, P R t.1 ∧ 0 < t.2 := by
      intro t ht; obtain ⟨a,b⟩ := h2 t ht
      obtain ⟨X,Y,r,e⟩ := (hA _).mp a
      exact ⟨⟨X,Y,r,fun k => by rw [e]⟩,b⟩
    obtain ⟨m,m4,ml,mc⟩ := toCancel c l h0 m (fun k => by
      by_cases hk : k < n
      · exact h3 k (List.mem_range.mpr hk)
      · exact lc_out l (fun t ht => (m t ht).1) k (by omega))
    rw [List.length_range] at h1
    exact hC m m4 (by omega) mc

def absum : List Nat → Fn → Int
  | [], _ => 0
  | k::K, q => (q k).natAbs + absum K q
theorem absum_bound (q x : Fn) (hx : ∀ k, x k = -1 ∨ x k = 0 ∨ x k = 1) : ∀ K, -(absum K q) ≤ dt K q x ∧ 0 ≤ absum K q
  | [] => by simp [absum,dt]
  | k::K => by
    obtain ⟨h1,h2⟩ := absum_bound q x hx K
    simp only [absum,dt]
    rcases hx k with h|h|h <;> rw [h] <;> omega
theorem g_upper (n : Nat) : Suff n n (fun R => Almost R) := by
  intro R c ⟨p,hp,⟨i0,hi⟩,hw⟩ hC
  let p' : Fn := fun k => if h : k < n then p ⟨k,h⟩ else 0
  have pw : (fun i : Fin n => p' i.1) = p := by funext i; simp [p']
  have pd : ∀ X Y : Ev n, dt (List.range n) p' (df X Y) = wt p X - wt p Y := by intro X Y; rw [wt_df,pw]
  obtain ⟨A,hA⟩ := pairs (fun X Y : Ev n => R X Y ∧ wt p X = wt p Y)
  have mem0 : i0.1 ∈ List.range n := List.mem_range.mpr i0.2
  rcases gordan ((List.range n).erase i0.1) (List.nodup_range.erase _) A with ⟨q,hq⟩|⟨l,h0,h1,h2,h3⟩
  · let q' : Fn := fun k => if k = i0.1 then 0 else q k
    have qd : ∀ x : Fn, dt (List.range n) q' x = dt ((List.range n).erase i0.1) q x := by
      intro x
      rw [dt_erase mem0]
      simp only [q',if_true]
      rw [show dt ((List.range n).erase i0.1) q' x = dt ((List.range n).erase i0.1) q x from
        dt_congr (fun k hk => by
          have : k ≠ i0.1 := ((List.Nodup.mem_erase_iff List.nodup_range).mp hk).1
          simp [q',this]) (fun _ _ => rfl)]
      simp
    let M := absum (List.range n) q' + 1
    have key := fun X Y : Ev n => comb_dt (List.range n) p' q' (df X Y) M 1
    refine rep_of c (fun i => M * p' i.1 + 1 * q' i.1) (fun X Y r => ?_)
    have e := wt_df (fun k => M * p' k + 1 * q' k) X Y
    rw [key,pd] at e
    have sm := fun k => (P_small (R := R) ⟨X,Y,r,fun k => rfl⟩ k).1
    obtain ⟨b1,b2⟩ := absum_bound q' (df X Y) sm (List.range n)
    have g := hw X Y r
    rcases Int.lt_or_eq_of_le g with g|g
    · have : M * 1 ≤ M * (wt p X - wt p Y) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    · have := hq _ ((hA _).mpr ⟨X,Y,⟨r,g.symm⟩,rfl⟩)
      rw [← qd] at this
      have z : wt p X - wt p Y = 0 := by omega
      rw [z] at e; simp only [Int.mul_zero] at e; omega
  · exfalso
    have m : ∀ t ∈ l, P R t.1 ∧ 0 < t.2 := by
      intro t ht; obtain ⟨a,b⟩ := h2 t ht
      obtain ⟨X,Y,r,e⟩ := (hA _).mp a
      exact ⟨⟨X,Y,r.1,fun k => by rw [e]⟩,b⟩
    have z0 : dt (List.range n) p' (lc l) = 0 := dt_lc_zero _ _ _ (fun t ht => by
      obtain ⟨X,Y,r,e⟩ := (hA _).mp (h2 t ht).1
      rw [e,pd]; omega)
    rw [dt_erase mem0,dt_zero_right h3] at z0
    have pi : p' i0.1 = p i0 := by simp [p']
    have z1 : lc l i0.1 = 0 := by
      rcases Int.mul_eq_zero.mp (show p' i0.1 * lc l i0.1 = 0 by omega) with h|h
      · rw [pi] at h; omega
      · exact h
    obtain ⟨m,m4,ml,mc⟩ := toCancel c l h0 m (fun k => by
      by_cases hk : k < n
      · by_cases hk' : k = i0.1
        · rw [hk']; exact z1
        · exact h3 k ((List.Nodup.mem_erase_iff List.nodup_range).mpr ⟨hk',List.mem_range.mpr hk⟩)
      · exact lc_out l (fun t ht => (m t ht).1) k (by omega))
    rw [List.length_erase_of_mem mem0,List.length_range] at h1
    have := i0.2
    exact hC m m4 (by omega) mc
end PFN
