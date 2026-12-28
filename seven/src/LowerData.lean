import Vector
namespace F7.Example7
set_option maxRecDepth 15000
set_option maxHeartbeats 0
-- The seven rows are from Conder and Slinko (Theorem 2).
-- Each separating vector accepts all positive directions except the corresponding row.
def basis : V := ⟨27,25,24,22,19,15,11⟩
def rows : List V := [
  ⟨-1,1,1,-1,0,0,0⟩,
  ⟨1,0,-1,-1,1,0,0⟩,
  ⟨1,-1,1,0,0,-1,-1⟩,
  ⟨-1,-1,0,1,1,0,1⟩,
  ⟨-1,1,-1,1,0,1,-1⟩,
  ⟨1,-1,1,-1,-1,1,0⟩,
  ⟨0,1,-1,1,-1,-1,1⟩]
def seps : Nat → V
  | 0 => ⟨164,149,143,134,114,91,66⟩
  | 1 => ⟨186,173,168,154,130,104,76⟩
  | 2 => ⟨176,164,156,143,124,100,74⟩
  | 3 => ⟨142,132,125,114,98,78,56⟩
  | 4 => ⟨138,127,123,111,97,75,58⟩
  | 5 => ⟨156,146,139,128,112,85,63⟩
  | 6 => ⟨145,134,130,118,104,82,58⟩
  | _ => zero

def pos (x : V) := decide (0 < dot basis x) || rows.contains x
def P (x : V) : Prop := legal x = true ∧ pos x = true
def tag (x : V) : Nat := rows.idxOf x
def sepOK (x : V) :=
  !pos x || (List.range 7).all (fun j => j == tag x || decide (0 < dot (seps j) x))
def initOK := init.all (fun i => decide (i < 2186) && pos (dir i))
theorem initCheck : initOK = true := by decide +kernel
theorem signCheck :
    (List.range 1093).all (fun i => pos (dir i) != pos (dir (flip i))) = true := by
  decide +kernel
theorem sepCheck : (List.range 2186).all (fun i => sepOK (dir i)) = true := by
  decide +kernel
def cycle7 := rows.map (fun x => ((x,1) : Term))
theorem cycleCheck :
    cycle7 ≠ [] ∧ (cycle7.all (fun t => legal t.1 && pos t.1 && decide (0 < t.2))) = true ∧
    combine cycle7 = zero := by decide +kernel
#print axioms sepCheck
end F7.Example7
