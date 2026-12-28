import Logic
/- Partial observations are sets of oriented differences. A fit may change with
   the sample. It must assign a strictly positive integer to each atom. -/
namespace F7.Partial
def Positive (p : V) : Prop :=
  0 < p.a ∧ 0 < p.b ∧ 0 < p.c ∧ 0 < p.d ∧ 0 < p.e ∧ 0 < p.f ∧ 0 < p.g
def Fits (S : V → Prop) : Prop :=
  ∃ p, Positive p ∧ ∀ x, S x → 0 < dot p x
theorem fits_sample {R : Rel} (c : Comparative R) (w : Weighted R) :
    Fits (Signed R) := by
  obtain ⟨p,hp⟩ := (weightEquiv c).mp w
  have h (a : V) (e : Event a) (n : a ≠ zero) := hp a ((rawOfComparative c).positive _ e n)
  refine ⟨p,?_,hp⟩
  have h0 := h ⟨1,0,0,0,0,0,0⟩ (by simp [Event]) (by decide)
  have h1 := h ⟨0,1,0,0,0,0,0⟩ (by simp [Event]) (by decide)
  have h2 := h ⟨0,0,1,0,0,0,0⟩ (by simp [Event]) (by decide)
  have h3 := h ⟨0,0,0,1,0,0,0⟩ (by simp [Event]) (by decide)
  have h4 := h ⟨0,0,0,0,1,0,0⟩ (by simp [Event]) (by decide)
  have h5 := h ⟨0,0,0,0,0,1,0⟩ (by simp [Event]) (by decide)
  have h6 := h ⟨0,0,0,0,0,0,1⟩ (by simp [Event]) (by decide)
  simp [dot] at h0 h1 h2 h3 h4 h5 h6
  exact ⟨h0,h1,h2,h3,h4,h5,h6⟩

def LocalFit (R : Rel) (n : Nat) :=
  ∀ l : List V, l.length ≤ n → (∀ x ∈ l, Signed R x) → Fits (fun x => x ∈ l)

theorem local_iff (bound : WidthBound 7) {R : Rel} (c : Comparative R) :
    Weighted R ↔ LocalFit R 7 := by
  constructor
  · intro w l _ hl
    obtain ⟨p,pos,h⟩ := fits_sample c w
    exact ⟨p,pos,fun x hx => h _ (hl _ hx)⟩
  · intro f
    apply Classical.byContradiction
    intro h
    obtain ⟨l,hn,hlen,hv,hz⟩ := (violationIff R 7).mp (bound _ c h)
    have hs : ∀ x ∈ l.map Prod.fst, Signed R x := by
      intro x hx
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
      exact (hv t ht).1
    obtain ⟨p,_,hp⟩ := f _ (by simpa) hs
    have e := positiveCombination (p:=p) hn (fun t ht =>
      ⟨hp _ (List.mem_map.mpr ⟨t,ht,rfl⟩),(hv t ht).2⟩)
    rw [hz,dot_zero] at e
    omega

open Example7
theorem seps_pos (i : Nat) (hi : i < 7) : Positive (seps i) := by
  have h : ∀ j : Fin 7, Positive (seps j.val) := by
    unfold Positive
    decide +kernel
  exact h ⟨i,hi⟩

theorem exact_obstruction (S : V → Prop) (hs : ∀ x, S x → P x) :
    ¬Fits S ↔ ∀ x ∈ rows, S x := by
  constructor
  · intro nf x hx
    apply Classical.byContradiction
    intro miss
    have hi : tag x < 7 := by
      change rows.idxOf x < rows.length
      exact List.idxOf_lt_length_iff.mpr hx
    apply nf
    refine ⟨seps (tag x),seps_pos _ hi,?_⟩
    intro y hy
    apply separates _ (hs _ hy) (List.mem_range.mpr hi)
    intro eq
    unfold tag at eq
    have bx := List.idxOf_lt_length_iff.mpr hx
    have by' : rows.idxOf y < rows.length := by rw [← eq]; exact bx
    have e : x = y := by
      calc
        x = rows[rows.idxOf x] := (List.getElem_idxOf bx).symm
        _ = rows[rows.idxOf y] := by simp [eq]
        _ = y := List.getElem_idxOf by'
    exact miss (e ▸ hy)
  · rintro allrows ⟨p,_,hp⟩
    obtain ⟨hn,_,hz⟩ := cycleCheck
    have e : 0 < dot p (combine cycle7) := by
      apply positiveCombination hn
      intro t ht
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
      exact ⟨hp _ (allrows x hx),Nat.zero_lt_one⟩
    rw [hz,dot_zero] at e
    omega
#print axioms local_iff
#print axioms exact_obstruction
end F7.Partial
