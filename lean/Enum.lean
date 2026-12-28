import Block
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PFN
def sm : List Int → Int
  | [] => 0
  | z::zs => z + sm zs
/-- all ternary `w` with `dot Z w = s` (for `Z` with positive entries) -/
def sols : List Int → Int → List L
  | [], s => if s = 0 then [[]] else []
  | z::zs, s => if s ≤ z + sm zs ∧ -(z + sm zs) ≤ s then
      (sols zs (s-z)).map (List.cons 1) ++ ((sols zs s).map (List.cons 0) ++ (sols zs (s+z)).map (List.cons (-1)))
    else []
theorem bound : ∀ (Z w : L), (∀ z ∈ Z, 0 < z) → Tern w → dot Z w ≤ sm Z ∧ -(sm Z) ≤ dot Z w ∧ 0 ≤ sm Z
  | [], w, _, _ => by simp [dot,sm]
  | z::zs, [], h, t => by
    have := bound zs [] (fun z hz => h z (by simp [hz])) (by simp [Tern])
    have h0 := h z (by simp)
    simp only [dot,sm]; omega
  | z::zs, x::w, h, t => by
    obtain ⟨tx,tw⟩ := tern_cons.mp t
    have := bound zs w (fun z hz => h z (by simp [hz])) tw
    have h0 := h z (by simp)
    simp only [dot,sm]
    rcases tx with rfl|rfl|rfl <;> omega
theorem sols_mem : ∀ (Z w : L), (∀ z ∈ Z, 0 < z) → w.length = Z.length → Tern w → w ∈ sols Z (dot Z w)
  | [], w, _, hl, _ => by
    have := List.eq_nil_of_length_eq_zero hl
    subst this; simp [sols,dot]
  | z::zs, [], _, hl, _ => by simp at hl
  | z::zs, x::w, h, hl, t => by
    have b := bound (z::zs) (x::w) h t
    obtain ⟨tx,tw⟩ := tern_cons.mp t
    have ih := sols_mem zs w (fun z hz => h z (by simp [hz])) (by simpa using hl) tw
    unfold sols
    rw [if_pos (by simpa only [sm] using ⟨b.1,b.2.1⟩)]
    simp only [List.mem_append,List.mem_map,dot]
    rcases tx with rfl|rfl|rfl
    · right; right
      exact ⟨w,by rwa [show z * -1 + dot zs w + z = dot zs w by omega],rfl⟩
    · right; left
      exact ⟨w,by rwa [show z * 0 + dot zs w = dot zs w by omega],rfl⟩
    · left
      exact ⟨w,by rwa [show z * 1 + dot zs w - z = dot zs w by omega],rfl⟩
def okRow (N : Nat) (q : L) (d : Int) (r : UR) : Bool :=
  r.w.length == N && r.w.all (fun x => x == -1 || x == 0 || x == 1) && dot q r.w == d*r.u && decide (0 < r.a) &&
    (r.u == 4 || r.u == -4 || r.u == 5 || r.u == -5)
def okSol (U : List UR) (u : Int) (w : L) : Bool :=
  (u == 0 && w.all (· == 0)) || U.any fun r => (u == r.u && w == r.w) || (u == -r.u && w == neg r.w)
def checkTop (N : Nat) (q : L) (d : Int) (U : List UR) : Bool :=
  U.length == N+1 && q.length == N && q.all (fun x => decide (0 < x)) && U.all (okRow N q d) &&
  (List.range N).all (fun k => S (fun r : UR => at' k r.w) (U.map (·.a)) U == 0) &&
  S (fun r : UR => v4 r.u) (U.map (·.a)) U == 5 && S (fun r : UR => v5 r.u) (U.map (·.a)) U == -4 &&
  RU.all (fun u => (sols q (d*u)).all (okSol U u))
theorem S_zero {α : Type} (f : α → Int) : ∀ (c : List Int) (Y : List α), (∀ a ∈ Y, f a = 0) → S f c Y = 0
  | [], Y, _ => by cases Y <;> rfl
  | _::_, [], _ => rfl
  | x::c, y::Y, h => by rw [S,h y (by simp),S_zero f c Y (fun a ha => h a (by simp [ha]))]; simp
theorem at_long {N k : Nat} {w : L} (h : w.length = N) (hk : N ≤ k) : at' k w = 0 := by
  simp [at',List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : w.length ≤ k)]
theorem Up.mk' {N : Nat} {q : L} {d : Int} {U : List UR} (hd : 0 < d) (c19 : ∀ x, d ∣ 19*x → d ∣ x)
    (c6 : ∀ x, d ∣ 6*x → d ∣ x) (h : checkTop N q d U = true)
    (ind : ∀ c : List Int, c.length = U.length → (∀ k, S (fun r : UR => at' k r.w) c U = 0) →
      ∃ s : Int, c = U.map fun r => s * r.a) : Up N q d U := by
  simp only [checkTop,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩ := h
  have R : ∀ r ∈ U, r.w.length = N ∧ Tern r.w ∧ dot q r.w = d*r.u ∧ 0 < r.a ∧ (r.u = 4 ∨ r.u = -4 ∨ r.u = 5 ∨ r.u = -5) := by
    intro r hr
    have := h4 r hr
    simp only [okRow,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at this
    obtain ⟨⟨⟨⟨a,b⟩,c⟩,e⟩,f⟩ := this
    exact ⟨a,fun x hx => by have := b x hx; omega,c,e,by omega⟩
  refine ⟨h1,h2,h3,hd,c19,c6,R,?_,?_,h6,h7,ind⟩
  · intro w u hl ht h1' h2' e
    have m := sols_mem q w h3 (by rw [hl,h2]) ht
    rw [e] at m
    have := h8 u (mU h1' h2') w m
    simp only [okSol,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.any_eq_true] at this
    exact this
  · intro k
    by_cases hk : k < N
    · exact h5 k (List.mem_range.mpr hk)
    · exact S_zero _ _ _ (fun r hr => at_long (R r hr).1 (by omega))
def okRow' (N : Nat) (q : L) (r : Row) : Bool :=
  r.2.length == N && r.2.all (fun x => x == -1 || x == 0 || x == 1) && dot q r.2 == 0 && decide (0 < r.1)
def checkExt (N : Nat) (q : L) (X : List Row) : Bool :=
  X.length == N && q.length == N && q.all (fun x => decide (0 < x)) && X.all (okRow' N q) &&
  (List.range N).all (fun k => S (fun r : Row => at' k r.2) (X.map (·.1)) X == 0) &&
  (sols q 0).all (fun w => w.all (· == 0) || X.any fun r => w == r.2 || w == neg r.2)
theorem Ext.mk' {N : Nat} {q : L} {X : List Row} (h : checkExt N q X = true)
    (ind : ∀ c : List Int, c.length = X.length → (∀ k, S (fun r : Row => at' k r.2) c X = 0) →
      ∃ s : Int, c = X.map fun r => s * r.1) : Ext N q X := by
  simp only [checkExt,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h8⟩ := h
  have R : ∀ r ∈ X, r.2.length = N ∧ Tern r.2 ∧ dot q r.2 = 0 ∧ 0 < r.1 := by
    intro r hr
    have := h4 r hr
    simp only [okRow',Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at this
    obtain ⟨⟨⟨a,b⟩,c⟩,e⟩ := this
    exact ⟨a,fun x hx => by have := b x hx; omega,c,e⟩
  refine ⟨h1,h2,h3,R,?_,?_,ind⟩
  · intro k
    by_cases hk : k < N
    · exact h5 k (List.mem_range.mpr hk)
    · exact S_zero _ _ _ (fun r hr => at_long (R r hr).1 (by omega))
  · intro w hl ht e
    have m := sols_mem q w h3 (by rw [hl,h2]) ht
    rw [e] at m
    have := h8 w m
    simp only [Bool.or_eq_true,beq_iff_eq,List.all_eq_true,List.any_eq_true] at this
    exact this
theorem S_dotU (c : List Int) (Y : List UR) (q : L) (N : Nat) (hq : q.length = N) (hY : ∀ r ∈ Y, r.w.length = N)
    (h : ∀ k, S (fun r : UR => at' k r.w) c Y = 0) : S (fun r : UR => dot q r.w) c Y = 0 := by
  have := S_dot c (Y.map fun r => (r.a,r.w)) q N hq (by
    intro r hr; obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr; exact hY t ht) (fun k => by rw [S_map]; exact h k)
  rwa [S_map] at this
end PFN
