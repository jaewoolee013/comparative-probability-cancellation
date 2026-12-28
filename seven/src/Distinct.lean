import Events
namespace F7
abbrev Comparison := (V × V) × Nat
def project (t : Comparison) : Term := (diff t.1.1 t.1.2,t.2)
def Allowed (R : Rel) (l : List Comparison) := ∀ t ∈ l,
  Event t.1.1 ∧ Event t.1.2 ∧ R t.1.1 t.1.2 ∧ 0 < t.2
def balance (l : List Comparison) := combine (l.map project)
/-- Definition 3 of Conder and Slinko, with at most n distinct ordered pairs. -/
def Violation (R : Rel) (n : Nat) :=
  ∃ l : List Comparison, l ≠ [] ∧ l.length ≤ n ∧ (l.map Prod.fst).Nodup ∧
    Allowed R l ∧ balance l = zero
def WidthBound (n : Nat) := ∀ R, Comparative R → ¬ Weighted R → Violation R n
def Width (n : Nat) := WidthBound n ∧ ∀ k, k < n → ¬ WidthBound k

variable {R : Rel}
theorem balanceCons (u : V × V) (k : Nat) (t : List Comparison) :
    balance ((u,k)::t) = add (scale k (diff u.1 u.2)) (balance t) := rfl
theorem bump {u : V × V} (k : Nat) {t : List Comparison} (a : Allowed R t)
    (h : u ∈ t.map Prod.fst) : ∃ v, Allowed R v ∧ v.map Prod.fst = t.map Prod.fst ∧
      balance v = add (scale k (diff u.1 u.2)) (balance t) := by
  induction t with
  | nil => simp at h
  | cons term t ih =>
    obtain ⟨x,n⟩ := term
    have hhead := a (x,n) (by simp)
    have ht : Allowed R t := fun s hs => a s (List.mem_cons_of_mem _ hs)
    rw [List.map_cons,List.mem_cons] at h
    rcases h with rfl|h
    · refine ⟨(u,k+n)::t,?_,rfl,?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · obtain ⟨h1,h2,h3,h4⟩ := hhead
          exact ⟨h1,h2,h3,Nat.add_pos_right _ h4⟩
        · exact ht _ hz
      · rw [balanceCons,balanceCons]
        simp only [scale,add,Int.natCast_add,Int.add_mul,V.mk.injEq]
        repeat' apply And.intro
        all_goals omega
    · obtain ⟨v,hv,ev,bv⟩ := ih ht h
      refine ⟨(x,n)::v,?_,by simp [ev],?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact hhead
        · exact hv _ hz
      · rw [balanceCons,balanceCons,bv]
        simp only [add,V.mk.injEq]
        repeat' apply And.intro
        all_goals omega

theorem unpack (l : List Term) (h : Valid (Signed R) l) :
    ∃ v : List Comparison, (l ≠ [] → v ≠ []) ∧ v.length ≤ l.length ∧
      (v.map Prod.fst).Nodup ∧ Allowed R v ∧ balance v = combine l := by
  induction l with
  | nil => exact ⟨[],by simp [Allowed,balance]⟩
  | cons term l ih =>
    obtain ⟨x,k⟩ := term
    obtain ⟨⟨a,b,ha,hb,r,e⟩,hk⟩ := h (x,k) (by simp)
    change diff a b = x at e
    subst x
    obtain ⟨v,_,len,nd,hv,eq⟩ := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    by_cases dup : (a,b) ∈ v.map Prod.fst
    · obtain ⟨w,hw,ew,bw⟩ := bump k hv dup
      have hm : (a,b) ∈ w.map Prod.fst := ew.symm ▸ dup
      have el := congrArg List.length ew
      simp only [List.length_map] at el
      refine ⟨w,?_,by simp only [List.length_cons];omega,by rw [ew];exact nd,hw,?_⟩
      · intro _ he
        simp [he] at hm
      · rw [bw,eq];rfl
    · refine ⟨((a,b),k)::v,by simp,by simpa using len,?_,?_,?_⟩
      · exact List.nodup_cons.mpr ⟨dup,nd⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact ⟨ha,hb,r,hk⟩
        · exact hv _ hz
      · rw [balanceCons,eq];rfl

theorem violationIff (R : Rel) (n : Nat) : Violation R n ↔ Cancel (Signed R) n := by
  constructor
  · rintro ⟨l,hn,hl,_,ha,hz⟩
    refine ⟨l.map project,by simp [hn],by simpa using hl,?_,hz⟩
    intro t ht
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    obtain ⟨u,v,r,k⟩ := ha s hs
    exact ⟨⟨_,_,u,v,r,rfl⟩,k⟩
  · rintro ⟨l,hn,hl,h,hz⟩
    obtain ⟨v,ne,len,nd,a,e⟩ := unpack l h
    exact ⟨v,ne hn,by omega,nd,a,e.trans hz⟩
theorem widthIff (n : Nat) : WidthBound n ↔ EventSuffices n := by
  simp only [WidthBound,EventSuffices,violationIff]
theorem distinctWidth {n : Nat} (h : EventWidth n) : Width n :=
  ⟨(widthIff n).mpr h.1,fun k hk he => h.2 k hk ((widthIff k).mp he)⟩
#print axioms distinctWidth
end F7
