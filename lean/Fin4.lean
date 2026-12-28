import Ext
set_option maxRecDepth 100000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1000
namespace PFN
def T3 : List Int := [-1,0,1]
def RU : List Int := [-5,-4,-3,-2,-1,0,1,2,3,4,5]
theorem mT {x : Int} (h : x = -1 ∨ x = 0 ∨ x = 1) : x ∈ T3 := by rcases h with rfl|rfl|rfl <;> decide
theorem mU {u : Int} (h1 : -5 ≤ u) (h2 : u ≤ 5) : u ∈ RU := by
  have : u = -5 ∨ u = -4 ∨ u = -3 ∨ u = -2 ∨ u = -1 ∨ u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
theorem fz' : ∀ x1 ∈ T3, ∀ x2 ∈ T3, ∀ x3 ∈ T3, ∀ x4 ∈ T3, ∀ u ∈ RU, 19*(0:Int) = 7*u - 4*(x1+2*x2+4*x3+8*x4) → ((u = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0) ∨
          (u = 4 ∧ x1 = -1 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 1) ∨ (u = -4 ∧ x1 = 1 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = -1) ∨
          (u = 4 ∧ x1 = 1 ∧ x2 = 1 ∧ x3 = 1 ∧ x4 = 0) ∨ (u = -4 ∧ x1 = -1 ∧ x2 = -1 ∧ x3 = -1 ∧ x4 = 0) ∨
          (u = 4 ∧ x1 = 1 ∧ x2 = -1 ∧ x3 = 0 ∧ x4 = 1) ∨ (u = -4 ∧ x1 = -1 ∧ x2 = 1 ∧ x3 = 0 ∧ x4 = -1) ∨
          (u = 4 ∧ x1 = 1 ∧ x2 = 1 ∧ x3 = -1 ∧ x4 = 1) ∨ (u = -4 ∧ x1 = -1 ∧ x2 = -1 ∧ x3 = 1 ∧ x4 = -1)) := by decide +kernel
theorem fz {u x1 x2 x3 x4 : Int} (t1 : x1 = -1 ∨ x1 = 0 ∨ x1 = 1) (t2 : x2 = -1 ∨ x2 = 0 ∨ x2 = 1)
    (t3 : x3 = -1 ∨ x3 = 0 ∨ x3 = 1) (t4 : x4 = -1 ∨ x4 = 0 ∨ x4 = 1)
    (h1 : -5 ≤ u) (h2 : u ≤ 5) (e3 : 19*(0:Int) = 7*u - 4*(x1+2*x2+4*x3+8*x4)) : (u = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0) ∨
          (u = 4 ∧ x1 = -1 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 1) ∨ (u = -4 ∧ x1 = 1 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = -1) ∨
          (u = 4 ∧ x1 = 1 ∧ x2 = 1 ∧ x3 = 1 ∧ x4 = 0) ∨ (u = -4 ∧ x1 = -1 ∧ x2 = -1 ∧ x3 = -1 ∧ x4 = 0) ∨
          (u = 4 ∧ x1 = 1 ∧ x2 = -1 ∧ x3 = 0 ∧ x4 = 1) ∨ (u = -4 ∧ x1 = -1 ∧ x2 = 1 ∧ x3 = 0 ∧ x4 = -1) ∨
          (u = 4 ∧ x1 = 1 ∧ x2 = 1 ∧ x3 = -1 ∧ x4 = 1) ∨ (u = -4 ∧ x1 = -1 ∧ x2 = -1 ∧ x3 = 1 ∧ x4 = -1) :=
  fz' _ (mT t1) _ (mT t2) _ (mT t3) _ (mT t4) _ (mU h1 h2) e3
theorem bz' : ∀ x1 ∈ T3, ∀ x2 ∈ T3, ∀ x3 ∈ T3, ∀ x4 ∈ T3, ∀ x5 ∈ T3, 6*(0:Int) = -(2*x1+5*x2+6*x3+8*x4+9*x5) → ((x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0) ∨
          (x1 = 0 ∧ x2 = 1 ∧ x3 = -1 ∧ x4 = -1 ∧ x5 = 1) ∨ (x1 = 0 ∧ x2 = -1 ∧ x3 = 1 ∧ x4 = 1 ∧ x5 = -1) ∨
          (x1 = 1 ∧ x2 = -1 ∧ x3 = -1 ∧ x4 = 0 ∧ x5 = 1) ∨ (x1 = -1 ∧ x2 = 1 ∧ x3 = 1 ∧ x4 = 0 ∧ x5 = -1) ∨
          (x1 = -1 ∧ x2 = 0 ∧ x3 = -1 ∧ x4 = 1 ∧ x5 = 0) ∨ (x1 = 1 ∧ x2 = 0 ∧ x3 = 1 ∧ x4 = -1 ∧ x5 = 0) ∨
          (x1 = 1 ∧ x2 = 1 ∧ x3 = -1 ∧ x4 = 1 ∧ x5 = -1) ∨ (x1 = -1 ∧ x2 = -1 ∧ x3 = 1 ∧ x4 = -1 ∧ x5 = 1)) := by decide +kernel
theorem bz {x1 x2 x3 x4 x5 : Int} (t1 : x1 = -1 ∨ x1 = 0 ∨ x1 = 1) (t2 : x2 = -1 ∨ x2 = 0 ∨ x2 = 1)
    (t3 : x3 = -1 ∨ x3 = 0 ∨ x3 = 1) (t4 : x4 = -1 ∨ x4 = 0 ∨ x4 = 1)
    (t5 : x5 = -1 ∨ x5 = 0 ∨ x5 = 1) (e3 : 6*(0:Int) = -(2*x1+5*x2+6*x3+8*x4+9*x5)) : (x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0) ∨
          (x1 = 0 ∧ x2 = 1 ∧ x3 = -1 ∧ x4 = -1 ∧ x5 = 1) ∨ (x1 = 0 ∧ x2 = -1 ∧ x3 = 1 ∧ x4 = 1 ∧ x5 = -1) ∨
          (x1 = 1 ∧ x2 = -1 ∧ x3 = -1 ∧ x4 = 0 ∧ x5 = 1) ∨ (x1 = -1 ∧ x2 = 1 ∧ x3 = 1 ∧ x4 = 0 ∧ x5 = -1) ∨
          (x1 = -1 ∧ x2 = 0 ∧ x3 = -1 ∧ x4 = 1 ∧ x5 = 0) ∨ (x1 = 1 ∧ x2 = 0 ∧ x3 = 1 ∧ x4 = -1 ∧ x5 = 0) ∨
          (x1 = 1 ∧ x2 = 1 ∧ x3 = -1 ∧ x4 = 1 ∧ x5 = -1) ∨ (x1 = -1 ∧ x2 = -1 ∧ x3 = 1 ∧ x4 = -1 ∧ x5 = 1) :=
  bz' _ (mT t1) _ (mT t2) _ (mT t3) _ (mT t4) _ (mT t5) e3
theorem fk_0' : ∀ x1 ∈ T3, ∀ x2 ∈ T3, ∀ x3 ∈ T3, ∀ x4 ∈ T3, ∀ u ∈ RU, 19*(4:Int) = 7*u - 4*(x1+2*x2+4*x3+8*x4) → (u = 4 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = -1 ∧ x4 = -1) := by decide +kernel
theorem fk_0 {u u' x1 x2 x3 x4 : Int} (t1 : x1 = -1 ∨ x1 = 0 ∨ x1 = 1) (t2 : x2 = -1 ∨ x2 = 0 ∨ x2 = 1)
    (t3 : x3 = -1 ∨ x3 = 0 ∨ x3 = 1) (t4 : x4 = -1 ∨ x4 = 0 ∨ x4 = 1)
    (h1 : -5 ≤ u) (h2 : u ≤ 5) (e3 : 19*u' = 7*u - 4*(x1+2*x2+4*x3+8*x4)) : u' = 4 → u = 4 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = -1 ∧ x4 = -1 :=
  fun h => fk_0' _ (mT t1) _ (mT t2) _ (mT t3) _ (mT t4) _ (mU h1 h2) (h ▸ e3)
theorem fk_1' : ∀ x1 ∈ T3, ∀ x2 ∈ T3, ∀ x3 ∈ T3, ∀ x4 ∈ T3, ∀ u ∈ RU, 19*(-4:Int) = 7*u - 4*(x1+2*x2+4*x3+8*x4) → (u = -4 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 1 ∧ x4 = 1) := by decide +kernel
theorem fk_1 {u u' x1 x2 x3 x4 : Int} (t1 : x1 = -1 ∨ x1 = 0 ∨ x1 = 1) (t2 : x2 = -1 ∨ x2 = 0 ∨ x2 = 1)
    (t3 : x3 = -1 ∨ x3 = 0 ∨ x3 = 1) (t4 : x4 = -1 ∨ x4 = 0 ∨ x4 = 1)
    (h1 : -5 ≤ u) (h2 : u ≤ 5) (e3 : 19*u' = 7*u - 4*(x1+2*x2+4*x3+8*x4)) : u' = -4 → u = -4 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 1 ∧ x4 = 1 :=
  fun h => fk_1' _ (mT t1) _ (mT t2) _ (mT t3) _ (mT t4) _ (mU h1 h2) (h ▸ e3)
theorem fk_2' : ∀ x1 ∈ T3, ∀ x2 ∈ T3, ∀ x3 ∈ T3, ∀ x4 ∈ T3, ∀ u ∈ RU, 19*(5:Int) = 7*u - 4*(x1+2*x2+4*x3+8*x4) → (u = 5 ∧ x1 = -1 ∧ x2 = -1 ∧ x3 = -1 ∧ x4 = -1) := by decide +kernel
theorem fk_2 {u u' x1 x2 x3 x4 : Int} (t1 : x1 = -1 ∨ x1 = 0 ∨ x1 = 1) (t2 : x2 = -1 ∨ x2 = 0 ∨ x2 = 1)
    (t3 : x3 = -1 ∨ x3 = 0 ∨ x3 = 1) (t4 : x4 = -1 ∨ x4 = 0 ∨ x4 = 1)
    (h1 : -5 ≤ u) (h2 : u ≤ 5) (e3 : 19*u' = 7*u - 4*(x1+2*x2+4*x3+8*x4)) : u' = 5 → u = 5 ∧ x1 = -1 ∧ x2 = -1 ∧ x3 = -1 ∧ x4 = -1 :=
  fun h => fk_2' _ (mT t1) _ (mT t2) _ (mT t3) _ (mT t4) _ (mU h1 h2) (h ▸ e3)
theorem fk_3' : ∀ x1 ∈ T3, ∀ x2 ∈ T3, ∀ x3 ∈ T3, ∀ x4 ∈ T3, ∀ u ∈ RU, 19*(-5:Int) = 7*u - 4*(x1+2*x2+4*x3+8*x4) → (u = -5 ∧ x1 = 1 ∧ x2 = 1 ∧ x3 = 1 ∧ x4 = 1) := by decide +kernel
theorem fk_3 {u u' x1 x2 x3 x4 : Int} (t1 : x1 = -1 ∨ x1 = 0 ∨ x1 = 1) (t2 : x2 = -1 ∨ x2 = 0 ∨ x2 = 1)
    (t3 : x3 = -1 ∨ x3 = 0 ∨ x3 = 1) (t4 : x4 = -1 ∨ x4 = 0 ∨ x4 = 1)
    (h1 : -5 ≤ u) (h2 : u ≤ 5) (e3 : 19*u' = 7*u - 4*(x1+2*x2+4*x3+8*x4)) : u' = -5 → u = -5 ∧ x1 = 1 ∧ x2 = 1 ∧ x3 = 1 ∧ x4 = 1 :=
  fun h => fk_3' _ (mT t1) _ (mT t2) _ (mT t3) _ (mT t4) _ (mU h1 h2) (h ▸ e3)
theorem bk_0' : ∀ x1 ∈ T3, ∀ x2 ∈ T3, ∀ x3 ∈ T3, ∀ x4 ∈ T3, ∀ x5 ∈ T3, 6*(4:Int) = -(2*x1+5*x2+6*x3+8*x4+9*x5) → (x1 = -1 ∧ x2 = -1 ∧ x3 = 0 ∧ x4 = -1 ∧ x5 = -1) := by decide +kernel
theorem bk_0 {u' x1 x2 x3 x4 x5 : Int} (t1 : x1 = -1 ∨ x1 = 0 ∨ x1 = 1) (t2 : x2 = -1 ∨ x2 = 0 ∨ x2 = 1)
    (t3 : x3 = -1 ∨ x3 = 0 ∨ x3 = 1) (t4 : x4 = -1 ∨ x4 = 0 ∨ x4 = 1)
    (t5 : x5 = -1 ∨ x5 = 0 ∨ x5 = 1) (e3 : 6*u' = -(2*x1+5*x2+6*x3+8*x4+9*x5)) : u' = 4 → x1 = -1 ∧ x2 = -1 ∧ x3 = 0 ∧ x4 = -1 ∧ x5 = -1 :=
  fun h => bk_0' _ (mT t1) _ (mT t2) _ (mT t3) _ (mT t4) _ (mT t5) (h ▸ e3)
theorem bk_1' : ∀ x1 ∈ T3, ∀ x2 ∈ T3, ∀ x3 ∈ T3, ∀ x4 ∈ T3, ∀ x5 ∈ T3, 6*(-4:Int) = -(2*x1+5*x2+6*x3+8*x4+9*x5) → (x1 = 1 ∧ x2 = 1 ∧ x3 = 0 ∧ x4 = 1 ∧ x5 = 1) := by decide +kernel
theorem bk_1 {u' x1 x2 x3 x4 x5 : Int} (t1 : x1 = -1 ∨ x1 = 0 ∨ x1 = 1) (t2 : x2 = -1 ∨ x2 = 0 ∨ x2 = 1)
    (t3 : x3 = -1 ∨ x3 = 0 ∨ x3 = 1) (t4 : x4 = -1 ∨ x4 = 0 ∨ x4 = 1)
    (t5 : x5 = -1 ∨ x5 = 0 ∨ x5 = 1) (e3 : 6*u' = -(2*x1+5*x2+6*x3+8*x4+9*x5)) : u' = -4 → x1 = 1 ∧ x2 = 1 ∧ x3 = 0 ∧ x4 = 1 ∧ x5 = 1 :=
  fun h => bk_1' _ (mT t1) _ (mT t2) _ (mT t3) _ (mT t4) _ (mT t5) (h ▸ e3)
theorem bk_2' : ∀ x1 ∈ T3, ∀ x2 ∈ T3, ∀ x3 ∈ T3, ∀ x4 ∈ T3, ∀ x5 ∈ T3, 6*(5:Int) = -(2*x1+5*x2+6*x3+8*x4+9*x5) → (x1 = -1 ∧ x2 = -1 ∧ x3 = -1 ∧ x4 = -1 ∧ x5 = -1) := by decide +kernel
theorem bk_2 {u' x1 x2 x3 x4 x5 : Int} (t1 : x1 = -1 ∨ x1 = 0 ∨ x1 = 1) (t2 : x2 = -1 ∨ x2 = 0 ∨ x2 = 1)
    (t3 : x3 = -1 ∨ x3 = 0 ∨ x3 = 1) (t4 : x4 = -1 ∨ x4 = 0 ∨ x4 = 1)
    (t5 : x5 = -1 ∨ x5 = 0 ∨ x5 = 1) (e3 : 6*u' = -(2*x1+5*x2+6*x3+8*x4+9*x5)) : u' = 5 → x1 = -1 ∧ x2 = -1 ∧ x3 = -1 ∧ x4 = -1 ∧ x5 = -1 :=
  fun h => bk_2' _ (mT t1) _ (mT t2) _ (mT t3) _ (mT t4) _ (mT t5) (h ▸ e3)
theorem bk_3' : ∀ x1 ∈ T3, ∀ x2 ∈ T3, ∀ x3 ∈ T3, ∀ x4 ∈ T3, ∀ x5 ∈ T3, 6*(-5:Int) = -(2*x1+5*x2+6*x3+8*x4+9*x5) → (x1 = 1 ∧ x2 = 1 ∧ x3 = 1 ∧ x4 = 1 ∧ x5 = 1) := by decide +kernel
theorem bk_3 {u' x1 x2 x3 x4 x5 : Int} (t1 : x1 = -1 ∨ x1 = 0 ∨ x1 = 1) (t2 : x2 = -1 ∨ x2 = 0 ∨ x2 = 1)
    (t3 : x3 = -1 ∨ x3 = 0 ∨ x3 = 1) (t4 : x4 = -1 ∨ x4 = 0 ∨ x4 = 1)
    (t5 : x5 = -1 ∨ x5 = 0 ∨ x5 = 1) (e3 : 6*u' = -(2*x1+5*x2+6*x3+8*x4+9*x5)) : u' = -5 → x1 = 1 ∧ x2 = 1 ∧ x3 = 1 ∧ x4 = 1 ∧ x5 = 1 :=
  fun h => bk_3' _ (mT t1) _ (mT t2) _ (mT t3) _ (mT t4) _ (mT t5) (h ▸ e3)
end PFN
