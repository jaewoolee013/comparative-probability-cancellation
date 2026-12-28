import Std
/-! Farkas' lemma with a Caratheodory bound, and Gordan's theorem, for finite
families of integer vectors restricted to a finite list `K` of coordinates. -/
namespace F7.Lin
abbrev Fn := Nat → Int
def dt : List Nat → Fn → Fn → Int
  | [], _, _ => 0
  | k::K, p, x => p k * x k + dt K p x
def lc : List (Fn × Nat) → Fn
  | [], _ => 0
  | (a,c)::r, k => (c:Int) * a k + lc r k

theorem dt_comb (K : List Nat) (p x y : Fn) (s t : Int) :
    dt K p (fun k => s * x k + t * y k) = s * dt K p x + t * dt K p y := by
  induction K with
  | nil => simp [dt]
  | cons k K ih => simp only [dt, ih]; grind
theorem comb_dt (K : List Nat) (p q x : Fn) (s t : Int) :
    dt K (fun k => s * p k + t * q k) x = s * dt K p x + t * dt K q x := by
  induction K with
  | nil => simp [dt]
  | cons k K ih => simp only [dt, ih]; grind
theorem dt_congr {K : List Nat} {p q x y : Fn} (h : ∀ k ∈ K, p k = q k) (h' : ∀ k ∈ K, x k = y k) :
    dt K p x = dt K q y := by
  induction K with
  | nil => rfl
  | cons k K ih =>
    simp only [dt]
    rw [h k (by simp), h' k (by simp), ih (fun j hj => h j (by simp [hj])) (fun j hj => h' j (by simp [hj]))]
theorem dt_zero_right {K : List Nat} {p x : Fn} (h : ∀ k ∈ K, x k = 0) : dt K p x = 0 := by
  induction K with
  | nil => rfl
  | cons k K ih => simp [dt, h k (by simp), ih (fun j hj => h j (by simp [hj]))]
theorem dt_lc_zero (K : List Nat) (p : Fn) (l : List (Fn × Nat)) (h : ∀ t ∈ l, dt K p t.1 = 0) :
    dt K p (lc l) = 0 := by
  induction l with
  | nil => exact dt_zero_right (fun _ _ => rfl)
  | cons t l ih =>
    obtain ⟨a,c⟩ := t
    have e : lc ((a,c)::l) = fun k => (c:Int) * a k + 1 * lc l k := by funext k; simp [lc]
    rw [e, dt_comb, ih (fun t ht => h t (by simp [ht])), h (a,c) (by simp)]; simp
theorem dt_erase {K : List Nat} {k : Nat} (hk : k ∈ K) (p x : Fn) :
    dt K p x = p k * x k + dt (K.erase k) p x := by
  induction K with
  | nil => simp at hk
  | cons j K ih =>
    by_cases h : j = k
    · subst h; simp [dt]
    · have hk' : k ∈ K := by simpa [Ne.symm h] using hk
      rw [List.erase_cons_tail (by simpa using h)]
      simp only [dt, ih hk']; omega
theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h|h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
theorem self_nonneg (K : List Nat) (x : Fn) : 0 ≤ dt K x x := by
  induction K with
  | nil => simp [dt]
  | cons k K ih => have := sq_nonneg (x k); simp only [dt]; omega
theorem self_pos {K : List Nat} {x : Fn} {k : Nat} (hk : k ∈ K) (h : x k ≠ 0) : 0 < dt K x x := by
  rw [dt_erase hk]
  have := self_nonneg (K.erase k) x
  have h1 := sq_nonneg (x k)
  have h2 : x k * x k ≠ 0 := Int.mul_ne_zero h h
  omega
theorem exists_ne {K : List Nat} {q a : Fn} (h : dt K q a ≠ 0) : ∃ k ∈ K, q k ≠ 0 := by
  induction K with
  | nil => simp [dt] at h
  | cons k K ih =>
    by_cases e : q k = 0
    · simp only [dt, e, Int.zero_mul, Int.zero_add] at h
      obtain ⟨j,hj,hq⟩ := ih h
      exact ⟨j, by simp [hj], hq⟩
    · exact ⟨k, by simp, e⟩

/-- pull a combination of modified vectors back to the original ones -/
theorem pull (A : List Fn) (a : Fn) (al : Int) (hal : 0 < al) (g : Fn → Int) (hg : ∀ x ∈ A, 0 ≤ g x)
    (l : List (Fn × Nat))
    (h : ∀ t ∈ l, t.1 ∈ A.map (fun x k => al * x k + g x * a k) ∧ 0 < t.2) :
    ∃ m : List (Fn × Nat), ∃ s : Int, 0 ≤ s ∧ m.length = l.length ∧ (∀ t ∈ m, t.1 ∈ A ∧ 0 < t.2) ∧
      ∀ k, lc l k = lc m k + s * a k := by
  induction l with
  | nil => exact ⟨[],0,by simp [lc]⟩
  | cons t l ih =>
    obtain ⟨v,c⟩ := t
    obtain ⟨m,s,hs,hl,hm,e⟩ := ih (fun t ht => h t (by simp [ht]))
    obtain ⟨hv,hc⟩ := h (v,c) (by simp)
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    refine ⟨(x, c * al.toNat)::m, s + c * g x, ?_, by simp [hl], ?_, ?_⟩
    · have := Int.mul_nonneg (Int.natCast_nonneg c) (hg x hx); omega
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact ⟨hx, Nat.mul_pos hc (by omega)⟩
      · exact hm t ht
    · intro k
      have ea : ((c * al.toNat : Nat) : Int) = c * al := by
        rw [Int.natCast_mul, Int.toNat_of_nonneg (by omega)]
      simp only [lc, e k, ea]
      grind

theorem farkas (m : Nat) : ∀ (K : List Nat) (A : List Fn) (b : Fn), A.length ≤ m → K.Nodup →
    (∃ d : Nat, 0 < d ∧ ∃ l : List (Fn × Nat), l.length ≤ K.length ∧ (∀ t ∈ l, t.1 ∈ A ∧ 0 < t.2) ∧
      ∀ k ∈ K, (d:Int) * b k = lc l k) ∨
    (∃ q : Fn, (∀ a ∈ A, 0 ≤ dt K q a) ∧ dt K q b < 0) := by
  induction m with
  | zero =>
    intro K A b hA _
    have : A = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    by_cases h : ∀ k ∈ K, b k = 0
    · exact Or.inl ⟨1, by omega, [], by simp, by simp, fun k hk => by simp [h k hk, lc]⟩
    · have ⟨k,hk⟩ := Classical.not_forall.mp h
      have ⟨hk,hb⟩ := Classical.not_imp.mp hk
      refine Or.inr ⟨fun k => -1 * b k + 0 * b k, by simp, ?_⟩
      rw [comb_dt]
      have := self_pos hk hb
      omega
  | succ m ih =>
    intro K A b hA nd
    cases A with
    | nil =>
      rcases ih K [] b (by simp) nd with h|h
      · exact Or.inl h
      · exact Or.inr h
    | cons a A =>
      simp only [List.length_cons] at hA
      rcases ih K A b (by omega) nd with ⟨d,hd,l,hl,hm,e⟩|⟨q,hq,hb⟩
      · exact Or.inl ⟨d,hd,l,hl,fun t ht => ⟨by simp [(hm t ht).1],(hm t ht).2⟩,e⟩
      by_cases ha : 0 ≤ dt K q a
      · refine Or.inr ⟨q,?_,hb⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact ha
        · exact hq x hx
      obtain ⟨k0,hk0,hq0⟩ := exists_ne (K:=K) (q:=q) (a:=a) (by omega)
      generalize hal : - dt K q a = al at *
      generalize hbe : - dt K q b = be at *
      have pal : 0 < al := by omega
      have pbe : 0 < be := by omega
      have nd' := nd.erase k0
      have len : (K.erase k0).length + 1 = K.length := by
        have := List.length_erase_of_mem hk0
        have := List.length_pos_of_mem hk0
        omega
      have nk : k0 ∉ K.erase k0 := by simp [nd.mem_erase_iff]
      rcases ih (K.erase k0) (A.map (fun x k => al * x k + dt K q x * a k))
          (fun k => al * b k + (-be) * a k) (by simpa using (by omega : A.length ≤ m)) nd' with
        ⟨d,hd,l,hl,hm,e⟩|⟨q',hq',hb'⟩
      · left
        have orth : ∀ t ∈ l, dt K q t.1 = 0 := by
          intro t ht
          obtain ⟨x,hx,ex⟩ := List.mem_map.mp (hm t ht).1
          rw [← ex, dt_comb]
          have : dt K q a = -al := by omega
          rw [this]; grind
        have all : ∀ k ∈ K, (d:Int) * (al * b k + (-be) * a k) = lc l k := by
          have z1 : dt K q (fun k => (d:Int) * (al * b k + (-be) * a k) + (-1) * lc l k) = 0 := by
            rw [dt_comb, dt_comb, dt_lc_zero K q l orth]
            have h1 : dt K q a = -al := by omega
            have h2 : dt K q b = -be := by omega
            rw [h1,h2]; grind
          rw [dt_erase hk0, dt_zero_right (K:=K.erase k0)] at z1
          · intro k hk
            by_cases hkk : k = k0
            · subst hkk
              have := (Int.mul_eq_zero.mp (by simpa using z1)).resolve_left hq0
              omega
            · exact e k ((nd.mem_erase_iff).mpr ⟨hkk,hk⟩)
          · intro k hk
            have := e k hk
            omega
        obtain ⟨m',s,hs,hl',hm',e'⟩ := pull A a al pal (dt K q) hq l hm
        refine ⟨d * al.toNat, Nat.mul_pos hd (by omega), (a, (d * be + s).toNat)::m', ?_, ?_, ?_⟩
        · simp only [List.length_cons]; omega
        · have : 0 < (d:Int) * be := Int.mul_pos (by omega) pbe
          intro t ht
          rcases List.mem_cons.mp ht with rfl|ht
          · exact ⟨by simp, by change 0 < (d * be + s).toNat; omega⟩
          · exact ⟨by simp [(hm' t ht).1],(hm' t ht).2⟩
        · intro k hk
          have h1 := all k hk
          have h2 := e' k
          have : 0 < (d:Int) * be := Int.mul_pos (by omega) pbe
          have ea : ((d * al.toNat : Nat) : Int) = d * al := by
            rw [Int.natCast_mul, Int.toNat_of_nonneg (by omega)]
          simp only [lc, ea, Int.toNat_of_nonneg (show 0 ≤ (d:Int) * be + s by omega)]
          grind
      · right
        let r : Fn := fun k => if k = k0 then 0 else q' k
        have hr : ∀ x : Fn, dt K r x = dt (K.erase k0) q' x := by
          intro x
          rw [dt_erase hk0]
          simp only [r, ite_true, Int.zero_mul, Int.zero_add]
          apply dt_congr
          · intro k hk
            have : k ≠ k0 := fun h => nk (h ▸ hk)
            simp [this]
          · intros; rfl
        refine ⟨fun k => al * r k + dt K r a * q k, ?_, ?_⟩
        · intro x hx
          rw [comb_dt]
          rcases List.mem_cons.mp hx with rfl|hx
          · have : dt K q x = -al := by omega
            rw [this]
            have : al * dt K r x + dt K r x * -al = 0 := by grind
            omega
          · have h := hq' _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
            rw [← hr, dt_comb] at h
            rw [Int.mul_comm (dt K r a)]; exact h
        · rw [comb_dt]
          rw [← hr, dt_comb] at hb'
          have : dt K q b = -be := by omega
          rw [this, Int.mul_comm (dt K r a)]; exact hb'

theorem gordan (K : List Nat) (nd : K.Nodup) (A : List Fn) :
    (∃ q : Fn, ∀ a ∈ A, 0 < dt K q a) ∨
    (∃ l : List (Fn × Nat), l ≠ [] ∧ l.length ≤ K.length + 1 ∧ (∀ t ∈ l, t.1 ∈ A ∧ 0 < t.2) ∧
      ∀ k ∈ K, lc l k = 0) := by
  induction A with
  | nil => exact Or.inl ⟨fun _ => 0, by simp⟩
  | cons a A ih =>
    rcases ih with ⟨q0,h0⟩|⟨l,hn,hl,hm,e⟩
    · rcases farkas A.length K A (fun k => -1 * a k + 0 * a k) (Nat.le_refl _) nd with
        ⟨d,hd,l,hl,hm,e⟩|⟨q,hq,hb⟩
      · right
        refine ⟨(a,d)::l, by simp, by simp; omega, ?_, ?_⟩
        · intro t ht
          rcases List.mem_cons.mp ht with rfl|ht
          · exact ⟨by simp, hd⟩
          · exact ⟨by simp [(hm t ht).1],(hm t ht).2⟩
        · intro k hk
          have := e k hk
          simp only [lc, ← this]; grind
      · left
        rw [dt_comb] at hb
        have ha : 0 < dt K q a := by omega
        let N : Int := (dt K q0 a).natAbs + 1
        refine ⟨fun k => N * q k + 1 * q0 k, ?_⟩
        intro x hx
        rw [comb_dt]
        rcases List.mem_cons.mp hx with rfl|hx
        · have : N * 1 ≤ N * dt K q x := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega
        · have := Int.mul_nonneg (show 0 ≤ N by omega) (hq x hx)
          have := h0 x hx
          omega
    · right
      exact ⟨l,hn,hl,fun t ht => ⟨by simp [(hm t ht).1],(hm t ht).2⟩,e⟩
#print axioms gordan
end F7.Lin
