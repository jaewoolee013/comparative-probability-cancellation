import Lin
import Sound
/-! If a nonzero weight is nonnegative on `P`, the problem drops to six dimensions,
where Gordan's theorem gives a cancellation of at most seven terms or a representation. -/
namespace F7.Star
open F7.Lin
def co (x : V) : Fn
  | 0 => x.a | 1 => x.b | 2 => x.c | 3 => x.d | 4 => x.e | 5 => x.f | 6 => x.g | _ => 0
def ofFn (f : Fn) : V := ⟨f 0,f 1,f 2,f 3,f 4,f 5,f 6⟩
abbrev full : List Nat := [0,1,2,3,4,5,6]
theorem of_co (x : V) : ofFn (co x) = x := rfl
theorem dot_dt (p x : V) : dot p x = dt full (co p) (co x) := by
  simp only [dot,full,dt,co]; omega
theorem dot_of (r : Fn) (x : V) : dot (ofFn r) x = dt full r (co x) := by
  simp only [dot,full,dt,co,ofFn]; omega
theorem legal_tern {c : Nat} (h : c < 2187) (n : c ≠ 1093) : legal (tern c) = true := by
  simp [legal,trits,tern,digit,zero]
  omega
theorem combine_map (l : List (Fn × Nat)) :
    combine (l.map fun t => (ofFn t.1,t.2)) = ofFn (lc l) := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨a,c⟩ := t
    simp only [List.map_cons,combine,ih]
    rfl
theorem mul_abs {r t : Int} (h1 : -1 ≤ t) (h2 : t ≤ 1) : -(r.natAbs : Int) ≤ r * t := by
  have : t = -1 ∨ t = 0 ∨ t = 1 := by omega
  rcases this with rfl|rfl|rfl <;> omega
theorem dot_bound (r x : V) (h : trits x = true) :
    -((r.a.natAbs + r.b.natAbs + r.c.natAbs + r.d.natAbs + r.e.natAbs + r.f.natAbs + r.g.natAbs : Nat) : Int)
      ≤ dot r x := by
  simp [trits] at h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := h
  have a1 := mul_abs (r:=r.a) h1.1 h1.2
  have a2 := mul_abs (r:=r.b) h2.1 h2.2
  have a3 := mul_abs (r:=r.c) h3.1 h3.2
  have a4 := mul_abs (r:=r.d) h4.1 h4.2
  have a5 := mul_abs (r:=r.e) h5.1 h5.2
  have a6 := mul_abs (r:=r.f) h6.1 h6.2
  have a7 := mul_abs (r:=r.g) h7.1 h7.2
  simp only [dot]
  omega

theorem weak {P : V → Prop} (cp : Cone P) (nc : ¬ Cancel P 7) (p : V)
    (hp : ∃ k ∈ full, co p k ≠ 0) (h : ∀ z, P z → 0 ≤ dot p z) : Represents P := by
  classical
  obtain ⟨k0,hk,hne⟩ := hp
  have nd : full.Nodup := by decide
  have ndK := nd.erase k0
  have len : (full.erase k0).length = 6 := by rw [List.length_erase_of_mem hk]; rfl
  have nk : k0 ∉ full.erase k0 := by simp [nd.mem_erase_iff]
  let A : List Fn := ((List.range 2187).filter
    (fun c => decide (P (tern c) ∧ dot p (tern c) = 0))).map (fun c => co (tern c))
  have memA (z : V) (hz : P z) (h0 : dot p z = 0) : co z ∈ A := by
    have hl := cp.domain z hz
    have ⟨h1,h2⟩ := encoded z (Bool.and_eq_true _ _ |>.mp hl).1
    refine List.mem_map.mpr ⟨enc z,?_,by rw [h2]⟩
    rw [List.mem_filter]
    exact ⟨List.mem_range.mpr (by omega),by rw [h2]; exact decide_eq_true ⟨hz,h0⟩⟩
  have ofA (a : Fn) (ha : a ∈ A) : ∃ z, a = co z ∧ P z ∧ dot p z = 0 := by
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
    have := of_decide_eq_true (List.mem_filter.mp hc).2
    exact ⟨_,rfl,this⟩
  rcases gordan _ ndK A with ⟨q,hq⟩|⟨l,ln,ll,lm,le⟩
  · let r : Fn := fun k => if k = k0 then 0 else q k
    have hr : ∀ x : Fn, dt full r x = dt (full.erase k0) q x := by
      intro x
      rw [dt_erase hk]
      simp only [r, ite_true, Int.zero_mul, Int.zero_add]
      apply dt_congr
      · intro k hk
        have : k ≠ k0 := fun h => nk (h ▸ hk)
        simp [this]
      · intros; rfl
    let R := ofFn r
    let N : Nat := 1 + (R.a.natAbs + R.b.natAbs + R.c.natAbs + R.d.natAbs + R.e.natAbs + R.f.natAbs + R.g.natAbs)
    refine ⟨add (scale N p) R, fun z hz => ?_⟩
    have e : dot (add (scale N p) R) z = N * dot p z + dot R z := by
      simp only [dot,add,scale]; grind
    rw [e]
    have h0 := h z hz
    by_cases hz0 : dot p z = 0
    · have := hq _ (memA z hz hz0)
      rw [hz0,dot_of,hr]; omega
    · have b := dot_bound R z (Bool.and_eq_true _ _ |>.mp (cp.domain z hz)).1
      have : (N:Int) * 1 ≤ N * dot p z := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
  · exfalso
    apply nc
    have o : dt full (co p) (lc l) = 0 := by
      apply dt_lc_zero
      intro t ht
      obtain ⟨z,ez,_,hz⟩ := ofA _ (lm t ht).1
      rw [ez,← dot_dt,hz]
    have all : ∀ k ∈ full, lc l k = 0 := by
      rw [dt_erase hk,dt_zero_right le] at o
      intro k hk'
      by_cases e : k = k0
      · subst e
        exact (Int.mul_eq_zero.mp (by simpa using o)).resolve_left hne
      · exact le k ((nd.mem_erase_iff).mpr ⟨e,hk'⟩)
    refine ⟨l.map fun t => (ofFn t.1,t.2),by simp [ln],by simp; omega,?_,?_⟩
    · intro t ht
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
      obtain ⟨z,ez,hz,_⟩ := ofA _ (lm s hs).1
      exact ⟨by change P (ofFn s.1); rw [ez,of_co]; exact hz,(lm s hs).2⟩
    · rw [combine_map]
      simp only [ofFn,zero,V.mk.injEq]
      exact ⟨all 0 (by simp),all 1 (by simp),all 2 (by simp),all 3 (by simp),all 4 (by simp),
        all 5 (by simp),all 6 (by simp)⟩
#print axioms weak
end F7.Star
