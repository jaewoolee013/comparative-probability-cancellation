import Fin4
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PFN
/-- a row of an upper block: carry `u`, coefficient `a`, ternary vector `w` -/
structure UR where
  u : Int
  a : Int
  w : L
deriving DecidableEq
def v4 (u : Int) : Int := if u = 4 then 1 else if u = -4 then -1 else 0
def v5 (u : Int) : Int := if u = 5 then 1 else if u = -5 then -1 else 0
structure Up (N : Nat) (q : L) (d : Int) (U : List UR) : Prop where
  ulen : U.length = N+1
  qlen : q.length = N
  qpos : ∀ x ∈ q, 0 < x
  dpos : 0 < d
  c19 : ∀ x, d ∣ 19*x → d ∣ x
  c6 : ∀ x, d ∣ 6*x → d ∣ x
  rows : ∀ r ∈ U, r.w.length = N ∧ Tern r.w ∧ dot q r.w = d*r.u ∧ 0 < r.a ∧ (r.u = 4 ∨ r.u = -4 ∨ r.u = 5 ∨ r.u = -5)
  cls : ∀ w u, w.length = N → Tern w → -5 ≤ u → u ≤ 5 → dot q w = d*u →
    (u = 0 ∧ ∀ x ∈ w, x = 0) ∨ ∃ r ∈ U, (u = r.u ∧ w = r.w) ∨ (u = -r.u ∧ w = neg r.w)
  zero : ∀ k, S (fun r : UR => at' k r.w) (U.map (·.a)) U = 0
  z4 : S (fun r : UR => v4 r.u) (U.map (·.a)) U = 5
  z5 : S (fun r : UR => v5 r.u) (U.map (·.a)) U = -4
  ind : ∀ c : List Int, c.length = U.length → (∀ k, S (fun r : UR => at' k r.w) c U = 0) →
    ∃ s : Int, c = U.map fun r => s * r.a

section sums
variable {α β : Type}
theorem S_map (f : β → Int) (g : α → β) : ∀ (c : List Int) (Y : List α), S f c (Y.map g) = S (fun a => f (g a)) c Y
  | [], Y => by cases Y <;> rfl
  | _::_, [] => rfl
  | x::c, y::Y => by simp only [List.map_cons,S,S_map f g c Y]
theorem S_lin (f g : α → Int) (s t : Int) : ∀ (c : List Int) (Y : List α),
    S (fun a => s * f a + t * g a) c Y = s * S f c Y + t * S g c Y
  | [], Y => by cases Y <;> simp [S]
  | _::_, [] => by simp [S]
  | x::c, y::Y => by simp only [S,S_lin f g s t c Y]; grind
theorem S_smul (f a : α → Int) (s : Int) : ∀ (Y : List α),
    S f (Y.map fun r => s * a r) Y = s * S f (Y.map a) Y
  | [] => by simp [S]
  | y::Y => by simp only [List.map_cons,S,S_smul f a s Y]; grind
theorem S_congr {f g : α → Int} (c : List Int) : ∀ {Y : List α}, (∀ a ∈ Y, f a = g a) → S f c Y = S g c Y := by
  induction c with
  | nil => intro Y _; cases Y <;> rfl
  | cons x c ih =>
    intro Y h
    cases Y with
    | nil => rfl
    | cons y Y => simp only [S]; rw [h y (by simp),ih (fun a ha => h a (by simp [ha]))]
end sums
theorem dot_mul (s : Int) : ∀ q w, dot (q.map (s * ·)) w = s * dot q w
  | [], _ => by simp [dot]
  | _::_, [] => by simp [dot]
  | x::xs, y::ys => by simp only [List.map_cons,dot,dot_mul s xs ys]; grind
theorem dot_zero : ∀ (q w : L), (∀ x ∈ w, x = 0) → dot q w = 0
  | [], _, _ => by simp [dot]
  | _::_, [], _ => by simp [dot]
  | x::xs, y::ys, h => by
    rw [dot,h y (by simp),dot_zero xs ys (fun x hx => h x (by simp [hx]))]; simp
theorem at_cons0 (x : Int) (w : L) : at' 0 (x::w) = x := rfl
theorem at_consS (x : Int) (w : L) (k : Nat) : at' (k+1) (x::w) = at' k w := by simp [at']
theorem at_rep (N k : Nat) : at' k (List.replicate N (0:Int)) = 0 :=
  at_all (fun x hx => (List.mem_replicate.mp hx).2) k
theorem all_zero {N : Nat} {w : L} (h : w.length = N) (z : ∀ x ∈ w, x = 0) : w = List.replicate N 0 :=
  List.eq_replicate_iff.mpr ⟨h,z⟩
theorem tern_cons {x : Int} {w : L} : Tern (x::w) ↔ (x = -1 ∨ x = 0 ∨ x = 1) ∧ Tern w := by
  simp [Tern]
theorem tern_rep (N : Nat) : Tern (List.replicate N 0) := fun x hx => by
  have := (List.mem_replicate.mp hx).2; omega
theorem neg_rep (N : Nat) : neg (List.replicate N 0) = List.replicate N 0 := by simp [neg]
theorem carry_cases {P : Int → Prop} {u : Int} (h : u = 4 ∨ u = -4 ∨ u = 5 ∨ u = -5) (h1 : P 4) (h2 : P (-4)) (h3 : P 5) (h4 : P (-5)) : P u := by
  rcases h with h|h|h|h <;> subst h <;> assumption

theorem bd {x : Int} (h : x = -1 ∨ x = 0 ∨ x = 1) : -1 ≤ x ∧ x ≤ 1 := by omega
theorem fb {u u' x1 x2 x3 x4 : Int} (t1 : -1 ≤ x1 ∧ x1 ≤ 1) (t2 : -1 ≤ x2 ∧ x2 ≤ 1) (t3 : -1 ≤ x3 ∧ x3 ≤ 1) (t4 : -1 ≤ x4 ∧ x4 ≤ 1)
    (h1 : -5 ≤ u) (h2 : u ≤ 5) (e3 : 19*u' = 7*u - 4*(x1+2*x2+4*x3+8*x4)) : -5 ≤ u' ∧ u' ≤ 5 := by omega
theorem bb {u' x1 x2 x3 x4 x5 : Int} (t1 : -1 ≤ x1 ∧ x1 ≤ 1) (t2 : -1 ≤ x2 ∧ x2 ≤ 1) (t3 : -1 ≤ x3 ∧ x3 ≤ 1) (t4 : -1 ≤ x4 ∧ x4 ≤ 1)
    (t5 : -1 ≤ x5 ∧ x5 ≤ 1) (e3 : 6*u' = -(2*x1+5*x2+6*x3+8*x4+9*x5)) : -5 ≤ u' ∧ u' ≤ 5 := by omega

/-- prefix on a repeating 4-atom block below a row with carry `u` -/
def pre (u : Int) (w : L) : L := (-v5 u)::(-v5 u)::(-v4 u - v5 u)::(-v4 u - v5 u)::w
def lift (r : UR) : UR := ⟨r.u,r.a,pre r.u r.w⟩
def stage (N : Nat) : List UR :=
  let z := List.replicate N (0:Int)
  [⟨4,2,-1::0::0::1::z⟩,⟨-4,1,-1::-1::-1::0::z⟩,⟨4,1,1::-1::0::1::z⟩,⟨-4,2,-1::-1::1::-1::z⟩]
def qstep (d : Int) (q : L) : L := (4*d)::(8*d)::(16*d)::(32*d)::q.map (19 * ·)

theorem c7 {d : Int} {m : Int} (h7 : ∀ y : Int, (7:Int) ∣ m*y → (7:Int) ∣ y) (hd : 0 < d)
    (h : ∀ x, d ∣ m*x → d ∣ x) (x : Int) (hx : 7*d ∣ m*x) : 7*d ∣ x := by
  obtain ⟨y,rfl⟩ := h x (Int.dvd_trans (Int.dvd_mul_left 7 d) hx)
  have h1 : d*7 ∣ d*(m*y) := by
    have e : m*(d*y) = d*(m*y) := by grind
    rwa [e,Int.mul_comm 7 d] at hx
  have h2 := h7 y (Int.dvd_of_mul_dvd_mul_left (by omega) h1)
  obtain ⟨z,rfl⟩ := h2
  exact ⟨z,by grind⟩

theorem Up.step {N : Nat} {q : L} {d : Int} {U : List UR} (H : Up N q d U) :
    Up (N+4) (qstep d q) (7*d) (stage N ++ U.map lift) where
  ulen := by simp [stage,H.ulen]
  qlen := by simp [qstep,H.qlen]
  qpos := by
    have := H.dpos
    intro x hx
    simp only [qstep,List.mem_cons] at hx
    rcases hx with rfl|rfl|rfl|rfl|hx <;> try omega
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have := H.qpos y hy; omega
  dpos := by have := H.dpos; omega
  c19 := c7 (fun y h => by omega) H.dpos H.c19
  c6 := c7 (fun y h => by omega) H.dpos H.c6
  rows := by
    intro r hr
    rcases List.mem_append.mp hr with hr|hr
    · simp only [stage,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl <;>
        exact ⟨by simp,by simp [tern_cons,tern_rep],by
          simp only [qstep,dot,dot_mul,dot_zero q _ (fun x hx => (List.mem_replicate.mp hx).2)]; grind,by simp only; omega,by simp⟩
    · obtain ⟨r,h,rfl⟩ := List.mem_map.mp hr
      obtain ⟨h1,h2,h3,h4,h5⟩ := H.rows r h
      refine ⟨by simp [lift,pre,h1],?_,?_,h4,h5⟩
      · simp only [lift,pre,tern_cons]
        refine carry_cases (P := fun u => (-v5 u = -1 ∨ -v5 u = 0 ∨ -v5 u = 1) ∧ (-v5 u = -1 ∨ -v5 u = 0 ∨ -v5 u = 1) ∧
          (-v4 u - v5 u = -1 ∨ -v4 u - v5 u = 0 ∨ -v4 u - v5 u = 1) ∧ (-v4 u - v5 u = -1 ∨ -v4 u - v5 u = 0 ∨ -v4 u - v5 u = 1) ∧ Tern r.w) h5 ?_ ?_ ?_ ?_ <;>
          simp [v4,v5,h2]
      · simp only [lift,pre,qstep,dot,dot_mul,h3]
        refine carry_cases (P := fun u => 4*d*(-v5 u) + (8*d*(-v5 u) + (16*d*(-v4 u - v5 u) + (32*d*(-v4 u - v5 u) + 19*(d*u)))) = 7*d*u) h5 ?_ ?_ ?_ ?_ <;>
          simp only [v4,v5] <;> simp <;> omega
  cls := by
    intro w u hl ht h1 h2 e
    match w, hl with
    | x1::x2::x3::x4::w, hl =>
      have hl : w.length = N := by simpa using hl
      simp only [tern_cons] at ht
      obtain ⟨t1,t2,t3,t4,tw⟩ := ht
      simp only [qstep,dot,dot_mul] at e
      have hd := H.dpos
      have e1 : 19 * dot q w = d * (7*u - 4*(x1+2*x2+4*x3+8*x4)) := by grind
      obtain ⟨u',hu⟩ := H.c19 _ ⟨_,e1⟩
      have e2 : d * (19*u') = d * (7*u - 4*(x1+2*x2+4*x3+8*x4)) := by rw [← e1,hu]; grind
      have e3 : 19*u' = 7*u - 4*(x1+2*x2+4*x3+8*x4) := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hd) e2
      obtain ⟨b1,b2⟩ := fb (bd t1) (bd t2) (bd t3) (bd t4) h1 h2 e3
      rcases H.cls w u' hl tw b1 b2 hu with ⟨h0,z⟩|⟨r,hr,h⟩
      · have zw := all_zero hl z
        subst h0
        have := fz t1 t2 t3 t4 h1 h2 e3
        rcases this with ⟨rfl,rfl,rfl,rfl,rfl⟩|h
        · left; refine ⟨rfl,fun x hx => ?_⟩
          simp only [List.mem_cons] at hx
          rcases hx with h|h|h|h|h <;> first | exact h | exact z x h
        · right; subst zw
          rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|
            ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
          · exact ⟨_,List.mem_append_left _ (List.mem_cons_self),Or.inl ⟨rfl,rfl⟩⟩
          · exact ⟨_,List.mem_append_left _ (List.mem_cons_self),Or.inr ⟨rfl,by simp [neg]⟩⟩
          · exact ⟨_,List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self),Or.inr ⟨rfl,by simp [neg]⟩⟩
          · exact ⟨_,List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self),Or.inl ⟨rfl,rfl⟩⟩
          · exact ⟨_,List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),Or.inl ⟨rfl,rfl⟩⟩
          · exact ⟨_,List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),Or.inr ⟨rfl,by simp [neg]⟩⟩
          · exact ⟨_,List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),Or.inr ⟨rfl,by simp [neg]⟩⟩
          · exact ⟨_,List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),Or.inl ⟨rfl,rfl⟩⟩
      · right
        refine ⟨lift r,List.mem_append_right _ (List.mem_map_of_mem hr),?_⟩
        have h5 := (H.rows r hr).2.2.2.2
        have key := And.intro (fk_0 t1 t2 t3 t4 h1 h2 e3) (And.intro (fk_1 t1 t2 t3 t4 h1 h2 e3) (And.intro (fk_2 t1 t2 t3 t4 h1 h2 e3) (fk_3 t1 t2 t3 t4 h1 h2 e3)))
        obtain ⟨k1,k2,k3,k4⟩ := key
        obtain ⟨ru,ra,rw'⟩ := r
        simp only at h h5
        rcases h with ⟨h,rfl⟩|⟨h,rfl⟩
        · left; subst h
          rcases h5 with h|h|h|h
          · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := k1 h; subst h; exact ⟨rfl,rfl⟩
          · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := k2 h; subst h; exact ⟨rfl,rfl⟩
          · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := k3 h; subst h; exact ⟨rfl,rfl⟩
          · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := k4 h; subst h; exact ⟨rfl,rfl⟩
        · right
          rcases h5 with h'|h'|h'|h' <;> subst h'
          · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := k2 h; exact ⟨rfl,rfl⟩
          · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := k1 (h.trans rfl); exact ⟨rfl,rfl⟩
          · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := k4 h; exact ⟨rfl,rfl⟩
          · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := k3 (h.trans rfl); exact ⟨rfl,rfl⟩
  zero := by
    intro k
    simp only [stage,List.cons_append,List.nil_append,List.map_cons,List.map_map,S,S_map]
    have a0 := H.z4; have a1 := H.z5
    have la : U.map ((fun r : UR => r.a) ∘ lift) = U.map (·.a) := rfl
    rw [la]
    match k with
    | 0 =>
      have := S_lin (fun r : UR => v5 r.u) (fun r : UR => v4 r.u) (-1) 0 (U.map (·.a)) U
      rw [S_congr (g := fun r : UR => -1 * v5 r.u + 0 * v4 r.u) _ (fun r _ => by simp only [lift,pre,at_cons0]; omega),this,a0,a1]; rfl
    | 1 =>
      have := S_lin (fun r : UR => v5 r.u) (fun r : UR => v4 r.u) (-1) 0 (U.map (·.a)) U
      rw [S_congr (g := fun r : UR => -1 * v5 r.u + 0 * v4 r.u) _ (fun r _ => by simp only [lift,pre,at_consS,at_cons0]; omega),this,a0,a1]; rfl
    | 2 =>
      have := S_lin (fun r : UR => v5 r.u) (fun r : UR => v4 r.u) (-1) (-1) (U.map (·.a)) U
      rw [S_congr (g := fun r : UR => -1 * v5 r.u + -1 * v4 r.u) _ (fun r _ => by simp only [lift,pre,at_consS,at_cons0]; omega),this,a0,a1]; rfl
    | 3 =>
      have := S_lin (fun r : UR => v5 r.u) (fun r : UR => v4 r.u) (-1) (-1) (U.map (·.a)) U
      rw [S_congr (g := fun r : UR => -1 * v5 r.u + -1 * v4 r.u) _ (fun r _ => by simp only [lift,pre,at_consS,at_cons0]; omega),this,a0,a1]; rfl
    | k+4 =>
      rw [S_congr (g := fun r : UR => at' k r.w) _ (fun r _ => by simp only [lift,pre,at_consS]),H.zero k]
      simp only [at_consS,at_rep]; rfl
  z4 := by
    simp only [stage,List.cons_append,List.nil_append,List.map_cons,List.map_map,S,S_map]
    have la : U.map ((fun r : UR => r.a) ∘ lift) = U.map (·.a) := rfl
    rw [la]
    have e : S (fun r : UR => v4 (lift r).u) (U.map (·.a)) U = 5 := H.z4
    rw [e]; rfl
  z5 := by
    simp only [stage,List.cons_append,List.nil_append,List.map_cons,List.map_map,S,S_map]
    have la : U.map ((fun r : UR => r.a) ∘ lift) = U.map (·.a) := rfl
    rw [la]
    have e : S (fun r : UR => v5 (lift r).u) (U.map (·.a)) U = -4 := H.z5
    rw [e]; rfl
  ind := by
    intro c hc h
    match c, hc with
    | c1::c2::c3::c4::c, hc =>
      have hc : c.length = U.length := by simpa [stage] using hc
      simp only [stage,List.cons_append,List.nil_append,S,S_map] at h
      obtain ⟨s,hs⟩ := H.ind c hc (fun k => by
        have := h (k+4)
        rw [S_congr (g := fun r : UR => at' k r.w) _ (fun r _ => by simp only [lift,pre,at_consS])] at this
        simp only [at_consS,at_rep] at this; omega)
      have a4 : S (fun r : UR => v4 r.u) c U = s*5 := by rw [hs,S_smul,H.z4]
      have a5 : S (fun r : UR => v5 r.u) c U = s*(-4) := by rw [hs,S_smul,H.z5]
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
      rw [S_congr (g := fun r : UR => -1 * v5 r.u + 0 * v4 r.u) _ (fun r _ => by simp only [lift,pre,at_cons0]; omega),S_lin,a4,a5] at h0
      rw [S_congr (g := fun r : UR => -1 * v5 r.u + 0 * v4 r.u) _ (fun r _ => by simp only [lift,pre,at_consS,at_cons0]; omega),S_lin,a4,a5] at h1
      rw [S_congr (g := fun r : UR => -1 * v5 r.u + -1 * v4 r.u) _ (fun r _ => by simp only [lift,pre,at_consS,at_cons0]; omega),S_lin,a4,a5] at h2
      rw [S_congr (g := fun r : UR => -1 * v5 r.u + -1 * v4 r.u) _ (fun r _ => by simp only [lift,pre,at_consS,at_cons0]; omega),S_lin,a4,a5] at h3
      simp only [at_consS,at_cons0] at h0 h1 h2 h3
      refine ⟨s,?_⟩
      simp only [stage,List.cons_append,List.nil_append,List.map_cons,List.map_map]
      have : c1 = s*2 ∧ c2 = s*1 ∧ c3 = s*1 ∧ c4 = s*2 := by omega
      obtain ⟨rfl,rfl,rfl,rfl⟩ := this
      rw [hs]; rfl

/-- prefix on the bottom 5 atoms (weights 2,5,6,8,9) below a row with carry `u` -/
def preB (r : UR) : Row :=
  (r.a,(-v4 r.u - v5 r.u)::(-v4 r.u - v5 r.u)::(-v5 r.u)::(-v4 r.u - v5 r.u)::(-v4 r.u - v5 r.u)::r.w)
def bottom (N : Nat) : List Row :=
  let z := List.replicate N (0:Int)
  [(1,0::1::-1::-1::1::z),(1,1::-1::-1::0::1::z),(1,-1::0::-1::1::0::z),(1,1::1::-1::1::-1::z)]
def qbot (d : Int) (q : L) : L := (2*d)::(5*d)::(6*d)::(8*d)::(9*d)::q.map (6 * ·)

theorem Up.close {N : Nat} {q : L} {d : Int} {U : List UR} (H : Up N q d U) :
    Ext (N+5) (qbot d q) (bottom N ++ U.map preB) where
  len := by simp [bottom,H.ulen]
  plen := by simp [qbot,H.qlen]
  ppos := by
    have := H.dpos
    intro x hx
    simp only [qbot,List.mem_cons] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|hx <;> try omega
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have := H.qpos y hy; omega
  rows := by
    intro r hr
    rcases List.mem_append.mp hr with hr|hr
    · simp only [bottom,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl <;>
        exact ⟨by simp,by simp [tern_cons,tern_rep],by
          simp only [qbot,dot,dot_mul,dot_zero q _ (fun x hx => (List.mem_replicate.mp hx).2)]; grind,by simp only; omega⟩
    · obtain ⟨r,h,rfl⟩ := List.mem_map.mp hr
      obtain ⟨h1,h2,h3,h4,h5⟩ := H.rows r h
      refine ⟨by simp [preB,h1],?_,?_,h4⟩
      · simp only [preB,tern_cons]
        refine carry_cases (P := fun u => (-v4 u - v5 u = -1 ∨ -v4 u - v5 u = 0 ∨ -v4 u - v5 u = 1) ∧ (-v4 u - v5 u = -1 ∨ -v4 u - v5 u = 0 ∨ -v4 u - v5 u = 1) ∧
          (-v5 u = -1 ∨ -v5 u = 0 ∨ -v5 u = 1) ∧ (-v4 u - v5 u = -1 ∨ -v4 u - v5 u = 0 ∨ -v4 u - v5 u = 1) ∧ (-v4 u - v5 u = -1 ∨ -v4 u - v5 u = 0 ∨ -v4 u - v5 u = 1) ∧ Tern r.w) h5 ?_ ?_ ?_ ?_ <;>
          simp [v4,v5,h2]
      · simp only [preB,qbot,dot,dot_mul,h3]
        refine carry_cases (P := fun u => 2*d*(-v4 u - v5 u) + (5*d*(-v4 u - v5 u) + (6*d*(-v5 u) + (8*d*(-v4 u - v5 u) + (9*d*(-v4 u - v5 u) + 6*(d*u))))) = 0) h5 ?_ ?_ ?_ ?_ <;>
          simp only [v4,v5] <;> simp <;> omega
  cls := by
    intro w hl ht e
    match w, hl with
    | x1::x2::x3::x4::x5::w, hl =>
      have hl : w.length = N := by simpa using hl
      simp only [tern_cons] at ht
      obtain ⟨t1,t2,t3,t4,t5,tw⟩ := ht
      simp only [qbot,dot,dot_mul] at e
      have hd := H.dpos
      have e1 : 6 * dot q w = d * (-(2*x1+5*x2+6*x3+8*x4+9*x5)) := by grind
      obtain ⟨u',hu⟩ := H.c6 _ ⟨_,e1⟩
      have e2 : d * (6*u') = d * (-(2*x1+5*x2+6*x3+8*x4+9*x5)) := by rw [← e1,hu]; grind
      have e3 : 6*u' = -(2*x1+5*x2+6*x3+8*x4+9*x5) := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hd) e2
      obtain ⟨b1,b2⟩ := bb (bd t1) (bd t2) (bd t3) (bd t4) (bd t5) e3
      rcases H.cls w u' hl tw b1 b2 hu with ⟨h0,z⟩|⟨r,hr,h⟩
      · have zw := all_zero hl z
        subst h0
        have := bz t1 t2 t3 t4 t5 e3
        rcases this with ⟨rfl,rfl,rfl,rfl,rfl⟩|h
        · left; intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with h|h|h|h|h|h <;> first | exact h | exact z x h
        · right; subst zw
          rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|
            ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
          · exact ⟨_,List.mem_append_left _ (List.mem_cons_self),Or.inl rfl⟩
          · exact ⟨_,List.mem_append_left _ (List.mem_cons_self),Or.inr (by simp [neg])⟩
          · exact ⟨_,List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self),Or.inl rfl⟩
          · exact ⟨_,List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self),Or.inr (by simp [neg])⟩
          · exact ⟨_,List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),Or.inl rfl⟩
          · exact ⟨_,List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),Or.inr (by simp [neg])⟩
          · exact ⟨_,List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),Or.inl rfl⟩
          · exact ⟨_,List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),Or.inr (by simp [neg])⟩
      · right
        refine ⟨preB r,List.mem_append_right _ (List.mem_map_of_mem hr),?_⟩
        have h5 := (H.rows r hr).2.2.2.2
        have key := And.intro (bk_0 t1 t2 t3 t4 t5 e3) (And.intro (bk_1 t1 t2 t3 t4 t5 e3) (And.intro (bk_2 t1 t2 t3 t4 t5 e3) (bk_3 t1 t2 t3 t4 t5 e3)))
        obtain ⟨k1,k2,k3,k4⟩ := key
        obtain ⟨ru,ra,rw'⟩ := r
        simp only at h h5
        rcases h with ⟨h,rfl⟩|⟨h,rfl⟩
        · left; subst h
          rcases h5 with h|h|h|h
          · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := k1 h; subst h; rfl
          · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := k2 h; subst h; rfl
          · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := k3 h; subst h; rfl
          · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := k4 h; subst h; rfl
        · right
          rcases h5 with h'|h'|h'|h' <;> subst h'
          · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := k2 h; rfl
          · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := k1 (h.trans rfl); rfl
          · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := k4 h; rfl
          · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := k3 (h.trans rfl); rfl
  zero := by
    intro k
    simp only [bottom,List.cons_append,List.nil_append,List.map_cons,List.map_map,S,S_map]
    have a0 := H.z4; have a1 := H.z5
    have la : U.map ((fun r : Row => r.1) ∘ preB) = U.map (·.a) := rfl
    rw [la]
    have P : ∀ x : Int, (∀ r : UR, at' k (preB r).2 = -1 * v5 r.u + x * v4 r.u) → S (fun r : UR => at' k (preB r).2) (U.map (·.a)) U = -1 * -4 + x * 5 := by
      intro x hx
      rw [S_congr (g := fun r : UR => -1 * v5 r.u + x * v4 r.u) _ (fun r _ => hx r),S_lin,a0,a1]
    match k with
    | 0 => rw [P (-1) (fun r => by simp only [preB,at_cons0]; omega)]; rfl
    | 1 => rw [P (-1) (fun r => by simp only [preB,at_cons0,at_consS]; omega)]; rfl
    | 2 => rw [P 0 (fun r => by simp only [preB,at_cons0,at_consS]; omega)]; rfl
    | 3 => rw [P (-1) (fun r => by simp only [preB,at_cons0,at_consS]; omega)]; rfl
    | 4 => rw [P (-1) (fun r => by simp only [preB,at_cons0,at_consS]; omega)]; rfl
    | k+5 =>
      rw [S_congr (g := fun r : UR => at' k r.w) _ (fun r _ => by simp only [preB,at_consS]),H.zero k]
      simp only [at_consS,at_rep]; rfl
  ind := by
    intro c hc h
    match c, hc with
    | c1::c2::c3::c4::c, hc =>
      have hc : c.length = U.length := by simpa [bottom] using hc
      simp only [bottom,List.cons_append,List.nil_append,S,S_map] at h
      obtain ⟨s,hs⟩ := H.ind c hc (fun k => by
        have := h (k+5)
        rw [S_congr (g := fun r : UR => at' k r.w) _ (fun r _ => by simp only [preB,at_consS])] at this
        simp only [at_consS,at_rep] at this; omega)
      have a4 : S (fun r : UR => v4 r.u) c U = s*5 := by rw [hs,S_smul,H.z4]
      have a5 : S (fun r : UR => v5 r.u) c U = s*(-4) := by rw [hs,S_smul,H.z5]
      have P : ∀ (k : Nat) (x : Int), (∀ r : UR, at' k (preB r).2 = -1 * v5 r.u + x * v4 r.u) → S (fun r : UR => at' k (preB r).2) c U = -1 * (s*(-4)) + x * (s*5) := by
        intro k x hx
        rw [S_congr (g := fun r : UR => -1 * v5 r.u + x * v4 r.u) _ (fun r _ => hx r),S_lin,a4,a5]
      have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
      rw [P 0 (-1) (fun r => by simp only [preB,at_cons0]; omega)] at h0
      rw [P 1 (-1) (fun r => by simp only [preB,at_cons0,at_consS]; omega)] at h1
      rw [P 2 0 (fun r => by simp only [preB,at_cons0,at_consS]; omega)] at h2
      rw [P 3 (-1) (fun r => by simp only [preB,at_cons0,at_consS]; omega)] at h3
      rw [P 4 (-1) (fun r => by simp only [preB,at_cons0,at_consS]; omega)] at h4
      simp only [at_consS,at_cons0] at h0 h1 h2 h3 h4
      refine ⟨s,?_⟩
      simp only [bottom,List.cons_append,List.nil_append,List.map_cons,List.map_map]
      have : c1 = s*1 ∧ c2 = s*1 ∧ c3 = s*1 ∧ c4 = s*1 := by omega
      obtain ⟨rfl,rfl,rfl,rfl⟩ := this
      rw [hs]; rfl

/-- all sizes in one residue class mod 4 from a single top block -/
theorem Up.all {t : Nat} {q : L} {d : Int} {U : List UR} (H : Up t q d U) (K : Nat) :
    ∃ q d U, Up (t+4*K) q d U := by
  induction K with
  | zero => exact ⟨q,d,U,H⟩
  | succ K ih => obtain ⟨q,d,U,h⟩ := ih; exact ⟨_,_,_,h.step⟩
end PFN
