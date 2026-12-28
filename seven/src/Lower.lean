import LowerData
namespace F7
theorem positiveCombination {p : V} {l : List Term} (hne : l ≠ [])
    (h : ∀ t ∈ l, 0 < dot p t.1 ∧ 0 < t.2) : 0 < dot p (combine l) := by
  induction l with
  | nil => contradiction
  | cons t l ih =>
    obtain ⟨x,k⟩ := t
    have ⟨hx,hk⟩ := h (x,k) (by simp)
    have hp : 0 < (k:Int) * dot p x := Int.mul_pos (by change 0 < k at hk; omega) hx
    rw [combine,dot_add,dot_smul]
    by_cases he : l = []
    · rw [he,combine,dot_zero]; omega
    · have hp' := ih he (fun y hy => h y (List.mem_cons_of_mem _ hy))
      omega

theorem cancelExcludes {R : V → Prop} {n : Nat} (h : Cancel R n) : ¬ Represents R := by
  rintro ⟨p,hp⟩
  obtain ⟨l,hn,_,hl,hz⟩ := h
  have he := positiveCombination (p:=p) hn (fun t ht => ⟨hp _ (hl t ht).1,(hl t ht).2⟩)
  rw [hz,dot_zero] at he
  omega

namespace Example7
theorem sign_unique (x : V) (h : legal x = true) : pos x ≠ pos (neg x) := by
  obtain ⟨i,hi,he⟩ := covers_cube x h
  have hc := List.all_eq_true.mp signCheck i (List.mem_range.mpr hi)
  simp only [bne_iff_ne] at hc
  rw [← vec_eq (i:=i) (by omega),← vec_eq (i:=flip i) (by unfold flip; omega),opposite hi] at hc
  rcases he with rfl|rfl
  · exact hc
  · rw [opposite hi,dbl]
    exact Ne.symm hc
theorem negLegal {x : V} (h : legal x = true) : legal (neg x) = true := by
  obtain ⟨i,hi,rfl|rfl⟩ := covers_cube x h
  · rw [← opposite hi]; exact legal_vec (by unfold flip; omega)
  · rw [opposite hi,dbl]; exact legal_vec (by omega)
theorem orientation (x : V) (h : legal x = true) : P x ∨ P (neg x) := by
  have hn := sign_unique x h
  unfold P
  have hl := negLegal h
  cases a : pos x <;> cases b : pos (neg x) <;> simp_all
theorem separates (x : V) (h : P x) {i : Nat} (hi : i ∈ List.range 7)
    (hx : i ≠ tag x) : 0 < dot (seps i) x := by
  have chk : sepOK x = true := by
    obtain ⟨j,hj,he⟩ := covers_cube x h.1
    have test (t : Nat) (ht : t < 2186) : sepOK (vec t) = true := by
      rw [vec_eq ht]
      exact List.all_eq_true.mp sepCheck _ (List.mem_range.mpr ht)
    rcases he with rfl|rfl
    · exact test j (by omega)
    · exact test (flip j) (by unfold flip; omega)
  simp only [sepOK,h.2,Bool.not_true,Bool.false_or] at chk
  simpa [hx] using List.all_eq_true.mp chk i hi

theorem noSix : ¬ Cancel P 6 := by
  rintro ⟨l,hn,hlen,h,hz⟩
  have missing : ∃ i ∈ List.range 7, i ∉ l.map (fun t => tag t.1) := by
    apply Classical.byContradiction; intro he
    have sub : List.range 7 ⊆ l.map (fun t => tag t.1) := by
      intro i hi
      apply Classical.byContradiction; intro h'
      exact he ⟨i,hi,h'⟩
    have hk := List.nodup_range.length_le_of_subset sub
    simp only [List.length_range,List.length_map] at hk
    omega
  obtain ⟨i,hi,hm⟩ := missing
  have hc : 0 < dot (seps i) (combine l) := by
    apply positiveCombination hn
    intro t ht
    refine ⟨separates _ (h _ ht).1 hi ?_,(h t ht).2⟩
    intro eq
    exact hm (List.mem_map.mpr ⟨t,ht,eq.symm⟩)
  rw [hz,dot_zero] at hc
  omega

theorem cone : Cone P where
  domain := fun _ h => h.1
  positive := by
    intro i hi
    have chk := List.all_eq_true.mp initCheck i hi
    simp only [Bool.and_eq_true,decide_eq_true_eq] at chk
    exact ⟨legal_vec chk.1,by rw [vec_eq chk.1]; exact chk.2⟩
  total := orientation
  asymm := fun x h k => sign_unique x h.1 (h.2.trans k.2.symm)
  closed := by
    intro x y hx hy hh
    rcases orientation _ hh with hp|hn
    · exact hp
    exfalso
    apply noSix
    refine ⟨[(x,1),(y,1),(neg (add x y),1)],by simp,by simp,?_,?_⟩
    · simp [Valid,hx,hy,hn]
    · simp [combine,scale,neg,add,zero]
      all_goals omega

theorem cycleWitness : Cancel P 7 := by
  have ⟨hne,ha,hz⟩ := cycleCheck
  refine ⟨cycle7,hne,by decide,?_,hz⟩
  intro t ht
  have hh := List.all_eq_true.mp ha t ht
  simpa only [P,Bool.and_eq_true,decide_eq_true_eq] using hh
theorem lower : ∀ k, k < 7 → ¬ Suffices k := by
  intro k hk h
  obtain ⟨l,hn,hl,hv,hz⟩ := h P cone (cancelExcludes cycleWitness)
  exact noSix ⟨l,hn,by omega,hv,hz⟩
#print axioms lower
end Example7
end F7
