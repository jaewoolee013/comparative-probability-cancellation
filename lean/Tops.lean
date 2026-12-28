import Enum
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
namespace PFN
def Z7 : L := [420,347,323,189,141,120,5]
def U7 : List UR := [⟨4,1,[-1,1,1,1,1,1,0]⟩,
  ⟨-5,1,[0,-1,-1,-1,-1,1,1]⟩,
  ⟨4,1,[1,-1,1,1,0,1,-1]⟩,
  ⟨-5,2,[-1,0,0,-1,-1,-1,-1]⟩,
  ⟨4,1,[1,0,1,-1,1,0,1]⟩,
  ⟨4,1,[1,1,-1,0,1,1,-1]⟩,
  ⟨4,1,[1,1,0,1,-1,-1,1]⟩,
  ⟨-5,1,[-1,-1,-1,1,1,-1,1]⟩]
theorem top7 : Up 7 Z7 175 U7 := by
  refine Up.mk' (by decide) (fun x h => by omega) (fun x h => by omega) (by decide +kernel) ?_
  · intro c hc h
    match c, hc with
    | [c1,c2,c3,c4,c5,c6,c7,c8], _ =>
      have e0 : c1 = c1*1 := by omega
      have e1 : c2 = c1*1 := by
        have g := S_dotU [c1,c2,c3,c4,c5,c6,c7,c8] U7 [35,-44,-46,-28,-32,10,15] 7 rfl (by decide) h
        simp only [S,U7,dot] at g
        clear h; omega
      have e2 : c3 = c1*1 := by
        have g := S_dotU [c1,c2,c3,c4,c5,c6,c7,c8] U7 [70,-78,-2,14,-9,-30,-45] 7 rfl (by decide) h
        simp only [S,U7,dot] at g
        clear h; omega
      have e3 : c4 = c1*2 := by
        have g := S_dotU [c1,c2,c3,c4,c5,c6,c7,c8] U7 [10,-9,-6,-8,-2,-15,-10] 7 rfl (by decide) h
        simp only [S,U7,dot] at g
        clear h; omega
      have e4 : c5 = c1*1 := by
        have g := S_dotU [c1,c2,c3,c4,c5,c6,c7,c8] U7 [70,-38,8,-56,36,-55,5] 7 rfl (by decide) h
        simp only [S,U7,dot] at g
        clear h; omega
      have e5 : c6 = c1*1 := by
        have g := S_dotU [c1,c2,c3,c4,c5,c6,c7,c8] U7 [70,-8,-72,-21,26,-30,-45] 7 rfl (by decide) h
        simp only [S,U7,dot] at g
        clear h; omega
      have e6 : c7 = c1*1 := by
        have g := S_dotU [c1,c2,c3,c4,c5,c6,c7,c8] U7 [70,-3,-27,14,-34,-55,5] 7 rfl (by decide) h
        simp only [S,U7,dot] at g
        clear h; omega
      have e7 : c8 = c1*1 := by
        have g := S_dotU [c1,c2,c3,c4,c5,c6,c7,c8] U7 [35,-64,-51,7,33,-65,-10] 7 rfl (by decide) h
        simp only [S,U7,dot] at g
        clear h; omega
      refine ⟨c1,?_⟩
      show [c1,c2,c3,c4,c5,c6,c7,c8] = [c1*1,c1*1,c1*1,c1*2,c1*1,c1*1,c1*1,c1*1]
      simp only [List.cons.injEq,and_true]
      exact ⟨e0,e1,e2,e3,e4,e5,e6,e7⟩
def Z8 : L := [1058,1014,724,527,364,305,303,162]
def U8 : List UR := [⟨4,3,[-1,1,1,0,1,1,1,0]⟩,
  ⟨-5,3,[0,-1,0,-1,-1,1,-1,-1]⟩,
  ⟨-5,2,[0,-1,-1,-1,1,-1,1,-1]⟩,
  ⟨5,1,[1,-1,1,1,0,1,1,1]⟩,
  ⟨-5,3,[-1,0,-1,1,-1,-1,-1,1]⟩,
  ⟨5,2,[1,0,1,1,1,-1,-1,0]⟩,
  ⟨4,1,[1,1,-1,-1,1,1,0,1]⟩,
  ⟨4,1,[1,1,-1,1,-1,0,1,-1]⟩,
  ⟨5,1,[1,1,1,-1,-1,-1,1,1]⟩]
theorem top8 : Up 8 Z8 413 U8 := by
  refine Up.mk' (by decide) (fun x h => by omega) (fun x h => by omega) (by decide +kernel) ?_
  · intro c hc h
    match c, hc with
    | [c1,c2,c3,c4,c5,c6,c7,c8,c9], _ =>
      have e0 : c1 = c4*3 := by
        have g := S_dotU [c1,c2,c3,c4,c5,c6,c7,c8,c9] U8 [-214,382,30,-155,63,-114,-162,-242] 8 rfl (by decide) h
        simp only [S,U8,dot] at g
        clear h; omega
      have e1 : c2 = c4*3 := by
        have g := S_dotU [c1,c2,c3,c4,c5,c6,c7,c8,c9] U8 [-104,286,3,-222,-35,-94,-264,-272] 8 rfl (by decide) h
        simp only [S,U8,dot] at g
        clear h; omega
      have e2 : c3 = c4*2 := by
        have g := S_dotU [c1,c2,c3,c4,c5,c6,c7,c8,c9] U8 [-87,136,-65,-146,70,-166,-62,-164] 8 rfl (by decide) h
        simp only [S,U8,dot] at g
        clear h; omega
      have e3 : c4 = c4*1 := by omega
      have e4 : c5 = c4*3 := by
        have g := S_dotU [c1,c2,c3,c4,c5,c6,c7,c8,c9] U8 [-186,305,-82,-127,-7,-184,-218,-137] 8 rfl (by decide) h
        simp only [S,U8,dot] at g
        clear h; omega
      have e5 : c6 = c4*2 := by
        have g := S_dotU [c1,c2,c3,c4,c5,c6,c7,c8,c9] U8 [-10,234,40,-69,84,-152,-216,-185] 8 rfl (by decide) h
        simp only [S,U8,dot] at g
        clear h; omega
      have e6 : c7 = c4*1 := by
        have g := S_dotU [c1,c2,c3,c4,c5,c6,c7,c8,c9] U8 [22,146,-88,-96,63,4,-103,-6] 8 rfl (by decide) h
        simp only [S,U8,dot] at g
        clear h; omega
      have e7 : c8 = c4*1 := by
        have g := S_dotU [c1,c2,c3,c4,c5,c6,c7,c8,c9] U8 [2,24,-8,2,-5,-5,-4,-22] 8 rfl (by decide) h
        simp only [S,U8,dot] at g
        clear h; omega
      have e8 : c9 = c4*1 := by
        have g := S_dotU [c1,c2,c3,c4,c5,c6,c7,c8,c9] U8 [-13,139,52,-131,-56,-115,-33,-34] 8 rfl (by decide) h
        simp only [S,U8,dot] at g
        clear h; omega
      refine ⟨c4,?_⟩
      show [c1,c2,c3,c4,c5,c6,c7,c8,c9] = [c4*3,c4*3,c4*2,c4*1,c4*3,c4*2,c4*1,c4*1,c4*1]
      simp only [List.cons.injEq,and_true]
      exact ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8⟩
def Z9 : L := [4122,3664,3520,2740,2668,2629,1936,318,55]
def U9 : List UR := [⟨4,2,[-1,0,1,1,0,1,1,1,1]⟩,
  ⟨-5,2,[1,-1,-1,-1,-1,-1,1,1,0]⟩,
  ⟨4,1,[0,1,-1,1,0,1,1,-1,-1]⟩,
  ⟨-5,1,[-1,1,-1,0,-1,0,-1,-1,1]⟩,
  ⟨4,2,[1,-1,1,0,1,1,-1,-1,1]⟩,
  ⟨-4,1,[-1,0,1,-1,-1,-1,1,-1,-1]⟩,
  ⟨-4,2,[-1,0,-1,-1,1,1,-1,0,-1]⟩,
  ⟨4,1,[1,1,0,-1,1,-1,1,0,1]⟩,
  ⟨-5,1,[-1,-1,-1,1,1,-1,0,-1,0]⟩,
  ⟨4,2,[1,1,1,1,-1,-1,-1,1,-1]⟩]
theorem top9 : Up 9 Z9 1769 U9 := by
  refine Up.mk' (by decide) (fun x h => by omega) (fun x h => by omega) (by decide +kernel) ?_
  · intro c hc h
    match c, hc with
    | [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10], _ =>
      have e0 : c1 = c3*2 := by
        have g := S_dotU [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10] U9 [-809,-326,552,-294,145,-428,-404,862,672] 9 rfl (by decide) h
        simp only [S,U9,dot] at g
        clear h; omega
      have e1 : c2 = c3*2 := by
        have g := S_dotU [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10] U9 [-298,-658,94,-550,-174,-560,-479,698,499] 9 rfl (by decide) h
        simp only [S,U9,dot] at g
        clear h; omega
      have e2 : c3 = c3*1 := by omega
      have e3 : c4 = c3*1 := by
        have g := S_dotU [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10] U9 [-395,42,-6,-266,-290,-303,-534,106,608] 9 rfl (by decide) h
        simp only [S,U9,dot] at g
        clear h; omega
      have e4 : c5 = c3*2 := by
        have g := S_dotU [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10] U9 [-208,-578,588,-467,116,-379,-738,226,562] 9 rfl (by decide) h
        simp only [S,U9,dot] at g
        clear h; omega
      have e5 : c6 = c3*1 := by
        have g := S_dotU [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10] U9 [-454,-207,535,-458,-87,-402,-148,-17,36] 9 rfl (by decide) h
        simp only [S,U9,dot] at g
        clear h; omega
      have e6 : c7 = c3*2 := by
        have g := S_dotU [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10] U9 [-728,-254,289,-750,406,-442,-814,791,198] 9 rfl (by decide) h
        simp only [S,U9,dot] at g
        clear h; omega
      have e7 : c8 = c3*1 := by
        have g := S_dotU [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10] U9 [-161,250,217,-404,464,-540,-146,294,418] 9 rfl (by decide) h
        simp only [S,U9,dot] at g
        clear h; omega
      have e8 : c9 = c3*1 := by
        have g := S_dotU [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10] U9 [-441,-392,56,124,348,-710,-323,190,222] 9 rfl (by decide) h
        simp only [S,U9,dot] at g
        clear h; omega
      have e9 : c10 = c3*2 := by
        have g := S_dotU [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10] U9 [-391,-151,527,-223,116,-806,-860,714,257] 9 rfl (by decide) h
        simp only [S,U9,dot] at g
        clear h; omega
      refine ⟨c3,?_⟩
      show [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10] = [c3*2,c3*2,c3*1,c3*1,c3*2,c3*1,c3*2,c3*1,c3*1,c3*2]
      simp only [List.cons.injEq,and_true]
      exact ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9⟩
def Z10 : L := [8821,8522,8495,7607,7590,7167,6121,1962,1333,78]
def U10 : List UR := [⟨4,1,[-1,0,1,1,1,-1,1,-1,1,0]⟩,
  ⟨-5,1,[1,-1,0,-1,-1,-1,1,-1,1,1]⟩,
  ⟨5,1,[0,-1,1,1,-1,1,1,1,1,-1]⟩,
  ⟨-5,1,[-1,1,1,-1,-1,0,-1,-1,-1,-1]⟩,
  ⟨4,1,[1,-1,1,-1,1,1,-1,1,1,1]⟩,
  ⟨-5,1,[-1,1,-1,1,-1,-1,0,-1,1,1]⟩,
  ⟨4,1,[1,0,-1,1,1,1,-1,-1,-1,-1]⟩,
  ⟨-5,1,[-1,0,-1,-1,1,-1,1,1,0,-1]⟩,
  ⟨4,1,[1,1,-1,-1,0,1,1,0,-1,0]⟩,
  ⟨-5,1,[-1,-1,-1,0,1,1,-1,1,-1,1]⟩,
  ⟨4,1,[1,1,1,1,-1,-1,-1,1,-1,0]⟩]
theorem top10 : Up 10 Z10 3299 U10 := by
  refine Up.mk' (by decide) (fun x h => by omega) (fun x h => by omega) (by decide +kernel) ?_
  · intro c hc h
    match c, hc with
    | [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11], _ =>
      have e0 : c1 = c1*1 := by omega
      have e1 : c2 = c1*1 := by
        have g := S_dotU [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11] U10 [1162,-2274,-1834,-1292,-2359,-964,-1024,-83,26,-538] 10 rfl (by decide) h
        simp only [S,U10,dot] at g
        clear h; omega
      have e2 : c3 = c1*1 := by
        have g := S_dotU [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11] U10 [180,-886,-1556,-132,-2631,1168,-840,1401,1310,-1730] 10 rfl (by decide) h
        simp only [S,U10,dot] at g
        clear h; omega
      have e3 : c4 = c1*1 := by
        have g := S_dotU [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11] U10 [-490,-154,-896,-1840,-2185,486,-2112,35,466,-1522] 10 rfl (by decide) h
        simp only [S,U10,dot] at g
        clear h; omega
      have e4 : c5 = c1*1 := by
        have g := S_dotU [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11] U10 [517,351,-657,-819,-354,349,-1313,670,1380,-387] 10 rfl (by decide) h
        simp only [S,U10,dot] at g
        clear h; omega
      have e5 : c6 = c1*1 := by
        have g := S_dotU [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11] U10 [22,1138,-2976,-456,-2191,436,-2302,941,2726,-578] 10 rfl (by decide) h
        simp only [S,U10,dot] at g
        clear h; omega
      have e6 : c7 = c1*1 := by
        have g := S_dotU [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11] U10 [728,-431,-1308,-94,-524,32,-1198,-52,533,-1132] 10 rfl (by decide) h
        simp only [S,U10,dot] at g
        clear h; omega
      have e7 : c8 = c1*1 := by
        have g := S_dotU [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11] U10 [366,-262,-2724,-1588,-1061,-1144,-1708,1859,1564,-2418] 10 rfl (by decide) h
        simp only [S,U10,dot] at g
        clear h; omega
      have e8 : c9 = c1*1 := by
        have g := S_dotU [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11] U10 [862,1402,-1440,-1072,-1273,1488,376,881,42,146] 10 rfl (by decide) h
        simp only [S,U10,dot] at g
        clear h; omega
      have e9 : c10 = c1*1 := by
        have g := S_dotU [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11] U10 [-706,-1730,-1668,-362,-1667,404,-1104,993,-1106,554] 10 rfl (by decide) h
        simp only [S,U10,dot] at g
        clear h; omega
      have e10 : c11 = c1*1 := by
        have g := S_dotU [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11] U10 [638,12,-530,-28,-858,-552,-778,897,-122,-267] 10 rfl (by decide) h
        simp only [S,U10,dot] at g
        clear h; omega
      refine ⟨c1,?_⟩
      show [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11] = [c1*1,c1*1,c1*1,c1*1,c1*1,c1*1,c1*1,c1*1,c1*1,c1*1,c1*1]
      simp only [List.cons.injEq,and_true]
      exact ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10⟩
end PFN
