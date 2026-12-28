import Vector
namespace F7
set_option maxHeartbeats 3000000
set_option pp.maxSteps 1200
def Closed (Q : V → Prop) : Prop :=
  ∀ x y, Q x → Q y → legal (add x y) = true → Q (add x y)
def Holds (Q : V → Prop) (path : List V) := ∀ x ∈ path, Q x
def Good (Q : V → Prop) (m : Nat) := ∀ i, marked m i = true → Q (vec i)
def Sound (path : List V) (m : Nat) :=
  ∀ Q, Closed Q → Holds Q path → Good Q m
def SoundRules (base : List V) (arr : Array Rule) :=
  ∀ r ∈ arr, r.i < 1093 ∧ Sound (vec r.i :: base) r.l ∧ Sound (vec (flip r.i) :: base) r.r

variable {Q : V → Prop} {l l' : List V} {m n i : Nat}
theorem good0 : Good Q 0 := by simp [Good,marked]
theorem goodBit (h : Q (vec i)) : Good Q (bit i) := by
  intro j hj
  simp [marked, bit, Nat.shiftLeft_eq, Nat.testBit_two_pow] at hj
  exact hj ▸ h
theorem goodOr (a : Good Q m) (b : Good Q n) : Good Q (m ||| n) := by
  intro i hi
  simp only [marked,Nat.testBit_or,Bool.or_eq_true] at hi
  exact hi.elim (a i) (b i)
theorem maskSound (ids : List Nat) : Sound (ids.map vec) (mask ids) := by
  intro Q cl h
  induction ids with
  | nil => exact good0
  | cons a t ih =>
    simp only [Holds,List.map_cons,List.mem_cons,forall_eq_or_imp] at h
    exact goodOr (goodBit h.1) (ih h.2)
theorem monoSound (h : Sound l m) (sub : l ⊆ l') : Sound l' m :=
  fun Q c u => h Q c (fun x hx => u x (sub hx))
theorem addSound (a : Sound l m) (b : Sound l n) : Sound l (m ||| n) :=
  fun Q c u => goodOr (a Q c u) (b Q c u)
theorem extendSound (a : Sound l m) (i : Nat) : Sound (vec i :: l) (m ||| bit i) := by
  apply addSound (monoSound a (List.subset_cons_of_subset _ (List.Subset.refl _)))
  intro Q _ h
  exact goodBit (h _ (by simp))
theorem deriveSound (s : ByteArray) (k o : Nat) (h : Sound l m) :
    Sound l (derive s k o m) := by
  induction k generalizing o m with
  | zero => exact h
  | succ k ih =>
    simp only [derive]
    split
    · rename_i he
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at he
      obtain ⟨⟨⟨hc,ha⟩,hb⟩,he⟩ := he
      apply ih
      apply addSound h
      intro Q cl u
      apply goodBit
      have g := h Q cl u
      rw [← he]
      exact cl _ _ (g _ ha) (g _ hb) (by rw [he]; exact legal_vec hc)
    · exact fun _ _ _ => good0
theorem rulesSound (s : ByteArray) (k o : Nat) (h : Sound l m)
    {a b : Array Rule} {p : Nat} (ha : SoundRules l a)
    (e : rules s m k o a = some (b,p)) : SoundRules l b := by
  induction k generalizing o a with
  | zero =>
    simp only [rules,Option.some.injEq,Prod.mk.injEq] at e
    exact e.1 ▸ ha
  | succ k ih =>
    simp only [rules] at e
    split at e
    · rename_i he
      simp only [Bool.and_eq_true,decide_eq_true_eq] at he
      refine ih _ ?_ e
      intro r hr
      rcases Array.mem_push.mp hr with hr|rfl
      · exact ha _ hr
      · exact ⟨he.1.1,deriveSound _ _ _ (extendSound h _),deriveSound _ _ _ (extendSound h _)⟩
    · contradiction
theorem covered (d : done m = true) (hi : i < 1093) :
    marked m i = true ∨ marked m (flip i) = true := by
  simp only [done,beq_iff_eq] at d
  have u := congrArg (fun x : Nat => x.testBit i) d
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight,Nat.shiftLeft_eq,
    Nat.one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true hi,Bool.and_true,Bool.or_eq_true] at u
  simpa [marked,flip,Nat.add_comm] using u

variable {P : V → Prop}
theorem repLeaf (h : Sound l m) (d : done m = true) {p : V} (w : sat p l = true)
    (c : Cone P) (u : Holds P l) : Represents P := by
  have g := h P c.closed u
  have q : Good (fun x => 0 < dot p x) m := by
    apply h
    · intro x y hx hy _
      rw [dot_add]; omega
    · simpa [sat,List.all_eq_true,Holds] using w
  refine ⟨p,fun x hx => ?_⟩
  obtain ⟨i,hi,rfl|rfl⟩ := covers_cube x (c.domain x hx)
  · rcases covered d hi with a|b
    · exact q _ a
    · exact False.elim (c.asymm _ hx (opposite hi ▸ g _ b))
  · rcases covered d hi with a|b
    · rw [opposite hi] at hx
      exact False.elim (c.asymm _ (g _ a) hx)
    · exact q _ b

theorem certValid (s : ByteArray) (k o : Nat) (g : Good P m)
    {t : List Term} (e : cert s m k o = some t) : t.length = k ∧ Valid P t := by
  induction k generalizing o t with
  | zero =>
    simp only [cert,Option.some.injEq] at e
    subst t; simp [Valid]
  | succ k ih =>
    simp only [cert] at e
    split at e
    · rename_i he
      simp only [Bool.and_eq_true,decide_eq_true_eq] at he
      cases hq : cert s m k (o+4) with
      | none => simp [hq] at e
      | some r =>
        simp only [hq,Option.map_some,Option.some.injEq] at e
        subst t
        have ⟨len,good⟩ := ih _ hq
        refine ⟨by simp [len],?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl|h'
        · exact ⟨g _ he.1,he.2⟩
        · exact good x h'
    · contradiction

theorem cancelLeaf (s : ByteArray) (k o : Nat) (g : Good P m)
    (hk : 0 < k) (hk' : k ≤ 7) (e : failLeaf s m k o ≠ 0) : Cancel P 7 := by
  unfold failLeaf at e
  cases hq : cert s m k o with
  | none => simp [hq] at e
  | some r =>
    rw [hq] at e
    simp only [ne_eq,ite_eq_right_iff,beq_iff_eq] at e
    have ⟨len,valid⟩ := certValid _ _ _ g hq
    have eq : combine r = zero := by
      by_cases h : combine r = zero
      · exact h
      · simp [h] at e
    exact ⟨r,List.ne_nil_of_length_pos (by omega),by omega,valid,eq⟩
def Win (path : List V) := ∀ P, Cone P → Holds P path → ¬ Represents P → Cancel P 7
theorem winSplit (hi : i < 1093) (a : Win (vec i :: l)) (b : Win (vec (flip i) :: l)) :
    Win l := by
  intro P c u nr
  rcases c.total _ (legal_vec (i:=i) (by omega)) with h|h
  · exact a P c (by simpa [Holds] using And.intro h u) nr
  · rw [← opposite hi] at h
    exact b P c (by simpa [Holds] using And.intro h u) nr
theorem playSound (s : ByteArray) {arr : Array Rule} {base : List V}
    (r : SoundRules base arr) (f o : Nat) (sub : base ⊆ l) (h : Sound l m)
    (e : play s arr f o m l ≠ 0) : Win l := by
  induction f generalizing o l m with
  | zero => simp [play] at e
  | succ f ih =>
    simp only [play] at e
    split at e
    · split at e
      · rename_i ht
        obtain ⟨hd,hw⟩ := Bool.and_eq_true _ _ |>.mp ht
        intro P c u nr
        exact False.elim (nr (repLeaf h hd hw c u))
      · contradiction
    · rename_i nz
      split at e
      · rename_i h7
        intro P c u _
        exact cancelLeaf _ _ _ (h P c.closed u) (by simp at nz; omega) h7 e
      · split at e
        · contradiction
        · rename_i rule he
          have ⟨hr,hl,hh⟩ := r _ (Array.mem_of_getElem? he)
          split at e
          · contradiction
          · rename_i mid
            simp only [beq_iff_eq] at mid
            apply winSplit hr
            · exact ih _ (List.subset_cons_of_subset _ sub)
                (addSound (monoSound h (List.subset_cons_of_subset _ (List.Subset.refl _)))
                  (monoSound hl (List.cons_subset_cons _ sub))) mid
            · exact ih _ (List.subset_cons_of_subset _ sub)
                (addSound (monoSound h (List.subset_cons_of_subset _ (List.Subset.refl _)))
                  (monoSound hh (List.cons_subset_cons _ sub))) e

def Cover (ids : List Nat) := Win (ids.map vec)
theorem splitCover (j : Nat) (hi : j < 1093) {ids : List Nat}
    (a : Cover (j::ids)) (b : Cover (flip j::ids)) : Cover ids :=
  winSplit hi a b
theorem stageSound (s : ByteArray) (o : Nat) (ids : List Nat)
    (e : stage s o ids ≠ 0) : Cover ids := by
  simp only [stage] at e
  split at e
  · contradiction
  · split at e
    · contradiction
    · rename_i arr start he
      have h := deriveSound s (rd s o) (o+2) (maskSound ids)
      have r := rulesSound _ _ _ h (by simp [SoundRules]) he
      exact playSound s r _ _ (List.Subset.refl _) h e
theorem outerSound (s : ByteArray) (f o : Nat) (ids : List Nat)
    (e : outer s f o ids ≠ 0) : Cover ids := by
  induction f generalizing o ids with
  | zero => simp [outer] at e
  | succ f ih =>
    simp only [outer] at e
    split at e
    · exact stageSound _ _ _ e
    · split at e
      · rename_i hi
        split at e
        · contradiction
        · rename_i mid
          simp only [beq_iff_eq] at mid
          exact splitCover _ (by omega) (ih _ _ mid) (ih _ _ e)
      · contradiction
theorem shardSound (ids : List Nat) (h : ∃ s : String, check ids s = true) : Cover ids := by
  obtain ⟨s,he⟩ := h
  simp only [check,Bool.and_eq_true,bne_iff_ne] at he
  exact outerSound _ _ _ _ he.2
theorem upper (h : Cover init) : Suffices 7 := by
  intro P c nr
  apply h P c _ nr
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  exact c.positive _ hi
#print axioms shardSound
#print axioms upper
end F7
