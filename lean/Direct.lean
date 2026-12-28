import Enum
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
namespace PFN
def P7 : L := [30,26,25,24,13,7,3]
def X7 : List Row := [(1,[1,0,0,-1,-1,1,0]),
  (1,[1,-1,-1,1,0,0,-1]),
  (1,[-1,1,0,1,-1,-1,0]),
  (1,[0,1,-1,-1,1,1,1]),
  (1,[1,-1,0,0,0,-1,1]),
  (1,[-1,1,1,-1,1,-1,-1]),
  (1,[-1,-1,1,1,0,1,0])]
theorem ext7 : Ext 7 P7 X7 := by
  refine Ext.mk' (by decide +kernel) ?_
  · intro c hc h
    match c, hc with
    | [c1,c2,c3,c4,c5,c6,c7], _ =>
      have e0 : c1 = c1*1 := by omega
      have e1 : c2 = c1*1 := by
        have g := S_dot [c1,c2,c3,c4,c5,c6,c7] X7 [6,5,4,6,4,1,0] 7 rfl (by decide) h
        simp only [S,X7,dot] at g
        clear h; omega
      have e2 : c3 = c1*1 := by
        have g := S_dot [c1,c2,c3,c4,c5,c6,c7] X7 [-6,-4,-5,-3,-2,-2,0] 7 rfl (by decide) h
        simp only [S,X7,dot] at g
        clear h; omega
      have e3 : c4 = c1*1 := by
        have g := S_dot [c1,c2,c3,c4,c5,c6,c7] X7 [-9,-7,-8,-6,-2,-2,0] 7 rfl (by decide) h
        simp only [S,X7,dot] at g
        clear h; omega
      have e4 : c5 = c1*1 := by
        have g := S_dot [c1,c2,c3,c4,c5,c6,c7] X7 [-12,-11,-10,-9,-4,-4,0] 7 rfl (by decide) h
        simp only [S,X7,dot] at g
        clear h; omega
      have e5 : c6 = c1*1 := by
        have g := S_dot [c1,c2,c3,c4,c5,c6,c7] X7 [1,1,1,1,1,0,0] 7 rfl (by decide) h
        simp only [S,X7,dot] at g
        clear h; omega
      have e6 : c7 = c1*1 := by
        have g := S_dot [c1,c2,c3,c4,c5,c6,c7] X7 [-6,-5,-4,-3,-1,-1,0] 7 rfl (by decide) h
        simp only [S,X7,dot] at g
        clear h; omega
      refine ⟨c1,?_⟩
      show [c1,c2,c3,c4,c5,c6,c7] = [c1*1,c1*1,c1*1,c1*1,c1*1,c1*1,c1*1]
      simp only [List.cons.injEq,and_true]
      exact ⟨e0,e1,e2,e3,e4,e5,e6⟩
def P8 : L := [77,76,66,63,57,27,17,15]
def X8 : List Row := [(1,[1,-1,1,0,-1,-1,1,0]),
  (1,[1,0,-1,-1,1,1,-1,-1]),
  (1,[0,-1,0,1,1,-1,-1,0]),
  (1,[1,-1,-1,1,-1,1,1,1]),
  (1,[0,1,-1,0,0,-1,1,0]),
  (1,[-1,1,1,-1,0,0,-1,1]),
  (1,[-1,1,0,1,-1,1,-1,-1]),
  (1,[-1,0,1,-1,1,0,1,0])]
theorem ext8 : Ext 8 P8 X8 := by
  refine Ext.mk' (by decide +kernel) ?_
  · intro c hc h
    match c, hc with
    | [c1,c2,c3,c4,c5,c6,c7,c8], _ =>
      have e0 : c1 = c1*1 := by omega
      have e1 : c2 = c1*1 := by
        have g := S_dot [c1,c2,c3,c4,c5,c6,c7,c8] X8 [-2,-1,-6,-3,3,3,-2,0] 8 rfl (by decide) h
        simp only [S,X8,dot] at g
        clear h; omega
      have e2 : c3 = c1*1 := by
        have g := S_dot [c1,c2,c3,c4,c5,c6,c7,c8] X8 [-7,-6,-6,-3,-2,-2,-2,0] 8 rfl (by decide) h
        simp only [S,X8,dot] at g
        clear h; omega
      have e3 : c4 = c1*1 := by
        have g := S_dot [c1,c2,c3,c4,c5,c6,c7,c8] X8 [-12,-11,-11,-8,-7,-2,-2,0] 8 rfl (by decide) h
        simp only [S,X8,dot] at g
        clear h; omega
      have e4 : c5 = c1*1 := by
        have g := S_dot [c1,c2,c3,c4,c5,c6,c7,c8] X8 [-16,-8,-18,-9,-6,-6,-1,0] 8 rfl (by decide) h
        simp only [S,X8,dot] at g
        clear h; omega
      have e5 : c6 = c1*1 := by
        have g := S_dot [c1,c2,c3,c4,c5,c6,c7,c8] X8 [-14,-12,-12,-11,-9,-4,-4,0] 8 rfl (by decide) h
        simp only [S,X8,dot] at g
        clear h; omega
      have e6 : c7 = c1*1 := by
        have g := S_dot [c1,c2,c3,c4,c5,c6,c7,c8] X8 [1,8,3,9,6,6,1,0] 8 rfl (by decide) h
        simp only [S,X8,dot] at g
        clear h; omega
      have e7 : c8 = c1*1 := by
        have g := S_dot [c1,c2,c3,c4,c5,c6,c7,c8] X8 [-4,-2,-2,-1,1,1,1,0] 8 rfl (by decide) h
        simp only [S,X8,dot] at g
        clear h; omega
      refine ⟨c1,?_⟩
      show [c1,c2,c3,c4,c5,c6,c7,c8] = [c1*1,c1*1,c1*1,c1*1,c1*1,c1*1,c1*1,c1*1]
      simp only [List.cons.injEq,and_true]
      exact ⟨e0,e1,e2,e3,e4,e5,e6,e7⟩
def P9 : L := [307,266,251,224,176,154,121,114,109]
def X9 : List Row := [(1,[0,-1,1,1,-1,-1,1,0,0]),
  (1,[1,-1,-1,1,1,1,-1,-1,-1]),
  (1,[-1,1,0,1,-1,0,-1,1,0]),
  (1,[1,0,-1,-1,-1,0,1,1,1]),
  (1,[0,0,1,-1,-1,1,0,-1,1]),
  (1,[1,1,-1,0,1,-1,-1,-1,-1]),
  (1,[-1,0,1,-1,0,1,1,1,-1]),
  (1,[0,-1,1,0,1,-1,-1,1,0]),
  (1,[-1,1,-1,0,1,0,1,-1,1])]
theorem ext9 : Ext 9 P9 X9 := by
  refine Ext.mk' (by decide +kernel) ?_
  · intro c hc h
    match c, hc with
    | [c1,c2,c3,c4,c5,c6,c7,c8,c9], _ =>
      have e0 : c1 = c1*1 := by omega
      have e1 : c2 = c1*1 := by
        have g := S_dot [c1,c2,c3,c4,c5,c6,c7,c8,c9] X9 [-16,-27,-39,-17,10,36,-34,4,0] 9 rfl (by decide) h
        simp only [S,X9,dot] at g
        clear h; omega
      have e2 : c3 = c1*1 := by
        have g := S_dot [c1,c2,c3,c4,c5,c6,c7,c8,c9] X9 [-52,-6,-45,-28,-22,8,-56,13,0] 9 rfl (by decide) h
        simp only [S,X9,dot] at g
        clear h; omega
      have e3 : c4 = c1*1 := by
        have g := S_dot [c1,c2,c3,c4,c5,c6,c7,c8,c9] X9 [-44,-47,-80,-74,-27,-10,-39,11,0] 9 rfl (by decide) h
        simp only [S,X9,dot] at g
        clear h; omega
      have e4 : c5 = c1*1 := by
        have g := S_dot [c1,c2,c3,c4,c5,c6,c7,c8,c9] X9 [-70,-50,-48,-88,-38,-6,-67,-37,0] 9 rfl (by decide) h
        simp only [S,X9,dot] at g
        clear h; omega
      have e5 : c6 = c1*1 := by
        have g := S_dot [c1,c2,c3,c4,c5,c6,c7,c8,c9] X9 [53,69,27,-5,35,17,-10,14,0] 9 rfl (by decide) h
        simp only [S,X9,dot] at g
        clear h; omega
      have e6 : c7 = c1*1 := by
        have g := S_dot [c1,c2,c3,c4,c5,c6,c7,c8,c9] X9 [46,64,44,8,53,60,16,43,0] 9 rfl (by decide) h
        simp only [S,X9,dot] at g
        clear h; omega
      have e7 : c8 = c1*1 := by
        have g := S_dot [c1,c2,c3,c4,c5,c6,c7,c8,c9] X9 [-93,-82,-70,-92,-10,-36,-75,-4,0] 9 rfl (by decide) h
        simp only [S,X9,dot] at g
        clear h; omega
      have e8 : c9 = c1*1 := by
        have g := S_dot [c1,c2,c3,c4,c5,c6,c7,c8,c9] X9 [-110,-63,-91,-76,-13,-25,-43,-27,0] 9 rfl (by decide) h
        simp only [S,X9,dot] at g
        clear h; omega
      refine ⟨c1,?_⟩
      show [c1,c2,c3,c4,c5,c6,c7,c8,c9] = [c1*1,c1*1,c1*1,c1*1,c1*1,c1*1,c1*1,c1*1,c1*1]
      simp only [List.cons.injEq,and_true]
      exact ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8⟩
def P10 : L := [941,769,675,608,561,408,276,155,154,119]
def X10 : List Row := [(1,[1,0,-1,1,0,-1,-1,-1,-1,1]),
  (1,[-1,-1,1,1,1,-1,0,1,0,1]),
  (1,[1,-1,1,-1,-1,1,-1,1,1,-1]),
  (1,[0,1,-1,1,-1,1,-1,0,-1,-1]),
  (1,[0,-1,-1,1,1,0,1,-1,1,0]),
  (1,[1,-1,-1,-1,1,0,1,1,0,1]),
  (1,[-1,1,1,0,-1,-1,1,1,1,-1]),
  (1,[-1,1,-1,0,1,1,-1,0,1,0]),
  (1,[0,1,1,-1,0,-1,0,-1,-1,-1]),
  (1,[0,0,1,-1,-1,1,1,-1,-1,1])]
theorem ext10 : Ext 10 P10 X10 := by
  refine Ext.mk' (by decide +kernel) ?_
  · intro c hc h
    match c, hc with
    | [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10], _ =>
      have e0 : c1 = c1*1 := by omega
      have e1 : c2 = c1*1 := by
        have g := S_dot [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10] X10 [12,10,12,10,11,8,5,4,0,0] 10 rfl (by decide) h
        simp only [S,X10,dot] at g
        clear h; omega
      have e2 : c3 = c1*1 := by
        have g := S_dot [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10] X10 [311,230,248,195,204,170,94,64,49,0] 10 rfl (by decide) h
        simp only [S,X10,dot] at g
        clear h; omega
      have e3 : c4 = c1*1 := by
        have g := S_dot [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10] X10 [449,373,337,324,306,255,169,110,21,0] 10 rfl (by decide) h
        simp only [S,X10,dot] at g
        clear h; omega
      have e4 : c5 = c1*1 := by
        have g := S_dot [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10] X10 [412,320,314,292,289,221,167,58,63,0] 10 rfl (by decide) h
        simp only [S,X10,dot] at g
        clear h; omega
      have e5 : c6 = c1*1 := by
        have g := S_dot [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10] X10 [246,198,169,142,187,136,113,82,7,0] 10 rfl (by decide) h
        simp only [S,X10,dot] at g
        clear h; omega
      have e6 : c7 = c1*1 := by
        have g := S_dot [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10] X10 [159,157,131,115,102,85,89,53,35,0] 10 rfl (by decide) h
        simp only [S,X10,dot] at g
        clear h; omega
      have e7 : c8 = c1*1 := by
        have g := S_dot [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10] X10 [75,101,82,52,102,85,33,25,21,0] 10 rfl (by decide) h
        simp only [S,X10,dot] at g
        clear h; omega
      have e8 : c9 = c1*1 := by
        have g := S_dot [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10] X10 [70,58,55,44,51,34,24,12,6,0] 10 rfl (by decide) h
        simp only [S,X10,dot] at g
        clear h; omega
      have e9 : c10 = c1*1 := by
        have g := S_dot [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10] X10 [18,29,53,22,34,68,46,6,-14,0] 10 rfl (by decide) h
        simp only [S,X10,dot] at g
        clear h; omega
      refine ⟨c1,?_⟩
      show [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10] = [c1*1,c1*1,c1*1,c1*1,c1*1,c1*1,c1*1,c1*1,c1*1,c1*1]
      simp only [List.cons.injEq,and_true]
      exact ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9⟩
def P11 : L := [3102,2625,2334,2213,1909,1745,1340,791,534,449,419]
def X11 : List Row := [(1,[1,-1,1,1,-1,-1,-1,0,0,-1,1]),
  (1,[-1,1,-1,1,1,-1,-1,1,1,1,0]),
  (1,[-1,1,1,-1,1,-1,0,-1,1,1,0]),
  (1,[1,-1,1,-1,-1,1,-1,1,1,0,-1]),
  (1,[-1,1,1,-1,0,-1,1,1,0,-1,1]),
  (1,[0,0,-1,1,1,1,-1,-1,-1,-1,-1]),
  (1,[1,-1,-1,-1,1,0,1,1,0,1,-1]),
  (1,[1,1,-1,-1,-1,0,1,1,-1,-1,-1]),
  (1,[-1,0,1,1,-1,0,1,-1,-1,1,0]),
  (1,[1,-1,-1,0,1,1,-1,-1,-1,1,1]),
  (1,[-1,0,0,1,-1,1,1,-1,1,-1,1])]
theorem ext11 : Ext 11 P11 X11 := by
  refine Ext.mk' (by decide +kernel) ?_
  · intro c hc h
    match c, hc with
    | [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11], _ =>
      have e0 : c1 = c1*1 := by omega
      have e1 : c2 = c1*1 := by
        have g := S_dot [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11] X11 [-183,36,-115,-41,-49,79,-75,98,-8,89,0] 11 rfl (by decide) h
        simp only [S,X11,dot] at g
        clear h; omega
      have e2 : c3 = c1*1 := by
        have g := S_dot [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11] X11 [284,370,238,114,218,230,137,-17,104,100,0] 11 rfl (by decide) h
        simp only [S,X11,dot] at g
        clear h; omega
      have e3 : c4 = c1*1 := by
        have g := S_dot [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11] X11 [136,248,232,90,128,358,42,163,38,101,0] 11 rfl (by decide) h
        simp only [S,X11,dot] at g
        clear h; omega
      have e4 : c5 = c1*1 := by
        have g := S_dot [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11] X11 [-680,-402,-322,-450,-221,-114,-210,23,-190,-86,0] 11 rfl (by decide) h
        simp only [S,X11,dot] at g
        clear h; omega
      have e5 : c6 = c1*1 := by
        have g := S_dot [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11] X11 [561,604,538,476,528,534,278,201,52,50,0] 11 rfl (by decide) h
        simp only [S,X11,dot] at g
        clear h; omega
      have e6 : c7 = c1*1 := by
        have g := S_dot [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11] X11 [334,264,274,258,339,300,288,160,81,94,0] 11 rfl (by decide) h
        simp only [S,X11,dot] at g
        clear h; omega
      have e7 : c8 = c1*1 := by
        have g := S_dot [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11] X11 [115,259,-1,-4,-15,161,54,30,-11,70,0] 11 rfl (by decide) h
        simp only [S,X11,dot] at g
        clear h; omega
      have e8 : c9 = c1*1 := by
        have g := S_dot [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11] X11 [153,279,261,206,144,298,152,131,-62,166,0] 11 rfl (by decide) h
        simp only [S,X11,dot] at g
        clear h; omega
      have e9 : c10 = c1*1 := by
        have g := S_dot [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11] X11 [-934,-668,-706,-729,-534,-302,-424,-189,-224,-22,0] 11 rfl (by decide) h
        simp only [S,X11,dot] at g
        clear h; omega
      have e10 : c11 = c1*1 := by
        have g := S_dot [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11] X11 [-342,-180,-263,-214,-174,24,-44,-71,40,-26,0] 11 rfl (by decide) h
        simp only [S,X11,dot] at g
        clear h; omega
      refine ⟨c1,?_⟩
      show [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11] = [c1*1,c1*1,c1*1,c1*1,c1*1,c1*1,c1*1,c1*1,c1*1,c1*1,c1*1]
      simp only [List.cons.injEq,and_true]
      exact ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10⟩
end PFN
