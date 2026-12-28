import Core
namespace F7
set_option maxHeartbeats 2000000
theorem beq_v (x y : V) : (x == y) = true ↔ x = y := by
  cases x; cases y
  simp [BEq.beq, instBEqV.beq]
instance : LawfulBEq V where
  eq_of_beq := (beq_v _ _).mp
  rfl := (beq_v _ _).mpr rfl
theorem vec_eq {i : Nat} (h : i < 2186) : vec i = dir i := by
  simp [vec,tab,h]
theorem opposite {i : Nat} (h : i < 1093) : vec (flip i) = neg (vec i) := by
  rw [vec_eq (i:=flip i) (by unfold flip; omega), vec_eq (by omega)]
  unfold dir flip
  rw [ite_eq_left h, ite_eq_right (by omega)]
  rw [show 1+(i+1093) = 1094+i by omega]
theorem dbl (x : V) : neg (neg x) = x := by simp [neg]
theorem posdot_neg (p x : V) : dot p (neg x) = -dot p x := by
  simp only [dot,neg,Int.mul_neg]
  omega
theorem dot_add (p x y : V) : dot p (add x y) = dot p x + dot p y := by
  simp only [dot,add,Int.mul_add]
  omega
theorem dot_smul (p x : V) (k : Nat) : dot p (scale k x) = k * dot p x := by
  simp only [dot,scale,Int.mul_add]
  simp only [Int.mul_left_comm p.a (k:Int), Int.mul_left_comm p.b (k:Int),
    Int.mul_left_comm p.c (k:Int), Int.mul_left_comm p.d (k:Int),
    Int.mul_left_comm p.e (k:Int), Int.mul_left_comm p.f (k:Int),
    Int.mul_left_comm p.g (k:Int)]
theorem dot_zero (p : V) : dot p zero = 0 := by simp [dot,zero]
theorem neg_tern {j : Nat} (h : j ≤ 2186) :
    neg (tern j) = tern (2186-j) := by
  simp only [tern,digit,Int.ofNat_eq_natCast,neg,V.mk.injEq]
  repeat' apply And.intro
  all_goals omega
theorem ternMid : tern 1093 = zero := by decide
theorem legal_vec {i : Nat} (h : i < 2186) : legal (vec i) = true := by
  rw [vec_eq h]
  unfold dir
  split
  all_goals
    simp [legal,trits,neg,tern,digit,zero]
    omega
def enc (x : V) : Nat :=
 (x.a+1).toNat+3*(x.b+1).toNat+9*(x.c+1).toNat+27*(x.d+1).toNat+
 81*(x.e+1).toNat+243*(x.f+1).toNat+729*(x.g+1).toNat
theorem encoded (x : V) (h : trits x = true) :
    enc x ≤ 2186 ∧ tern (enc x) = x := by
  obtain ⟨a,b,c,d,e,f,g⟩ := x
  simp [trits] at h
  simp only [enc,tern,digit,Int.ofNat_eq_natCast,V.mk.injEq]
  repeat' apply And.intro
  all_goals omega
theorem covers_cube (x : V) (hx : legal x = true) :
    ∃ i, i < 1093 ∧ (x = vec i ∨ x = vec (flip i)) := by
  have ⟨ht,h0⟩ := Bool.and_eq_true _ _ |>.mp hx
  obtain ⟨he,hx'⟩ := encoded x ht
  have hn : enc x ≠ 1093 := by
    intro hm
    rw [hm,ternMid] at hx'
    simp [← hx'] at h0
  by_cases h : 1094 ≤ enc x
  · refine ⟨enc x-1094,by omega,Or.inl ?_⟩
    rw [vec_eq (by omega),dir,ite_eq_left (by omega),Nat.add_sub_of_le h,hx']
  · refine ⟨1092-enc x,by omega,Or.inr ?_⟩
    rw [opposite (by omega),vec_eq (by omega),dir,ite_eq_left (by omega),
        neg_tern (by omega),show 2186-(1094+(1092-enc x)) = enc x by omega,hx']
end F7
