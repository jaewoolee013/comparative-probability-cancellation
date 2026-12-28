import Lean
import Check
/-! Literal tables. Every literal is tied to its definition by a kernel computation. -/
namespace F7.Star
set_option linter.deprecated false
open Lean Elab Command
/-- declare `n : Nat := lit` -/
def addLit (n : Name) (v : Nat) : CoreM Unit :=
  addDecl <| .defnDecl { name := n, levelParams := [], type := mkConst ``Nat, value := mkRawNatLit v,
                         hints := .abbrev, safety := .safe }
/-- declare `n : rhs = lit` with proof `Eq.refl lit`, checked by the kernel -/
def addEqLit (n : Name) (rhs : Expr) (c : Name) : CoreM Unit :=
  let ty := mkApp3 (mkConst ``Eq [levelOne]) (mkConst ``Nat) rhs (mkConst c)
  let pf := mkApp2 (mkConst ``Eq.refl [levelOne]) (mkConst ``Nat) (mkConst c)
  addDecl <| .thmDecl { name := n, levelParams := [], type := ty, value := pf }
def lanesE (f : Expr) : Expr := mkApp2 (mkConst ``lanes) f (mkRawNatLit 2187)
elab "#f7_tables" : command => liftCoreM do
  let ns := `F7.Star
  for k in [0:7] do
    addLit (ns ++ s!"LO{k}".toName) (lanes (lo k) 2187)
    addLit (ns ++ s!"HI{k}".toName) (lanes (hi k) 2187)
    addLit (ns ++ s!"DG{k}".toName) (lanes (dg k) 2187)
    let kk := mkRawNatLit k
    addEqLit (ns ++ s!"LO{k}_eq".toName) (lanesE (mkApp (mkConst ``lo) kk)) (ns ++ s!"LO{k}".toName)
    addEqLit (ns ++ s!"HI{k}_eq".toName) (lanesE (mkApp (mkConst ``hi) kk)) (ns ++ s!"HI{k}".toName)
    addEqLit (ns ++ s!"DG{k}_eq".toName) (lanesE (mkApp (mkConst ``dg) kk)) (ns ++ s!"DG{k}".toName)
  addLit (ns ++ `ONES) ones
  addEqLit (ns ++ `ONES_eq) (mkConst ``ones) (ns ++ `ONES)
#f7_tables
noncomputable def con : Con := ⟨DG0,DG1,DG2,DG3,DG4,DG5,DG6,ONES,
  DG0_eq.symm,DG1_eq.symm,DG2_eq.symm,DG3_eq.symm,DG4_eq.symm,DG5_eq.symm,DG6_eq.symm,ONES_eq.symm⟩
noncomputable def pick (d a b : Nat) : Nat := bif Nat.beq d 1 then ONES else bif Nat.beq d 2 then a else b
noncomputable def maskLit (x : Nat) : Nat :=
  pick (dg 0 x) LO0 HI0 &&& (pick (dg 1 x) LO1 HI1 &&& (pick (dg 2 x) LO2 HI2 &&& (pick (dg 3 x) LO3 HI3 &&&
  (pick (dg 4 x) LO4 HI4 &&& (pick (dg 5 x) LO5 HI5 &&& pick (dg 6 x) LO6 HI6)))))
theorem maskAt_pick {k x a b : Nat} (ha : lanes (lo k) 2187 = a) (hb : lanes (hi k) 2187 = b) :
    maskAt k x = pick (dg k x) a b := by
  have hx := dg_lt k x
  have : dg k x = 1 ∨ dg k x = 2 ∨ dg k x = 0 := by omega
  unfold pick
  rcases this with e|e|e
  · rw [maskAt_one e, e, ONES_eq]; exact (cond_true _ _).symm
  · rw [maskAt_two e, e, ha]; exact ((cond_false _ _).trans (cond_true _ _)).symm
  · rw [maskAt_zero e, e, hb]; exact ((cond_false _ _).trans (cond_false _ _)).symm
theorem maskOf_lit (x : Nat) : maskOf x = maskLit x := by
  unfold maskOf maskLit
  rw [maskAt_pick LO0_eq HI0_eq,maskAt_pick LO1_eq HI1_eq,maskAt_pick LO2_eq HI2_eq,maskAt_pick LO3_eq HI3_eq,
    maskAt_pick LO4_eq HI4_eq,maskAt_pick LO5_eq HI5_eq,maskAt_pick LO6_eq HI6_eq]
noncomputable def elLit (x pos m w : Nat) : Bool :=
  Nat.blt x 2187 && (!Nat.beq x 1093 && (Nat.beq pos (10*x) && (Nat.beq m (maskLit x) && Nat.beq w (wide x))))
theorem elOK_of {x pos m w : Nat} (h : elLit x pos m w = true) : elOK x pos m w = true := by
  unfold elOK; rw [maskOf_lit]; exact h
def elName (x : Nat) : Name := `F7.Star.E ++ s!"e{x}".toName
elab "#f7_elements" : command => liftCoreM do
  let lows := (Array.range 7).map fun k => lanes (lo k) 2187
  let highs := (Array.range 7).map fun k => lanes (hi k) 2187
  for x in [0:2187] do
    if x != 1093 then
      let m := (List.range 7).foldl (fun acc k =>
        if dg k x = 1 then acc else acc &&& (if dg k x = 2 then lows[k]! else highs[k]!)) ones
      let l := [x, 10*x, m, wide x].map mkRawNatLit
      let pf := mkAppN (mkConst ``elOK_of) (l.toArray.push
        (mkApp2 (mkConst ``Eq.refl [levelOne]) (mkConst ``Bool) (mkConst ``Bool.true)))
      let v := mkAppN (mkConst ``El.mk) (l.toArray.push pf)
      let ty := mkConst ``El
      addDecl <| .defnDecl { name := elName x, levelParams := [], type := ty, value := v, hints := .abbrev, safety := .safe }
#f7_elements

theorem sound0 (C : Con) (t : T) (S : Nat) (h : check C false t S = true) : Cov S :=
  sound C false t S h (fun q => by cases q)
theorem sound1 (C : Con) (t : T) (S : Nat) (h : check C true t S = true) (p : pending t) : Cov S :=
  sound C true t S h (fun _ => p)

/-! ### Reading certificate files. This part is untrusted: it only builds terms, which
the kernel then checks in full. -/
def hexVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - 48 else c.toNat - 87
/-- dense hexadecimal bit set to a state with stride ten -/
def spread (s : String) : Nat := Id.run do
  let mut r := 0
  for c in s.toList do
    let d := hexVal c
    r := (r <<< 40) ||| ((d &&& 1) ||| (((d >>> 1) &&& 1) <<< 10) ||| (((d >>> 2) &&& 1) <<< 20)
      ||| (((d >>> 3) &&& 1) <<< 30))
  return r
structure Out where
  t : Expr
  p : Expr
  isOpen : Bool
deriving Inhabited
partial def parseT (a : Array Nat) (H : Array (Name × Nat)) (i : Nat) : Out × Nat :=
  let nat (j : Nat) := mkRawNatLit a[j]!
  let el (j : Nat) := mkConst (elName a[j]!)
  match a[i]! with
  | 0 => (⟨mkAppN (mkConst ``T.star) ((List.range 7).toArray.map fun k => nat (i+1+k)), mkConst ``True.intro, false⟩, i+8)
  | 1 =>
    let (l,j) := parseT a H (i+2)
    let (r,j) := parseT a H j
    let pr := mkApp4 (mkConst ``And.intro) (mkApp (mkConst ``pending) l.t) (mkApp (mkConst ``pending) r.t) l.p r.p
    (⟨mkApp3 (mkConst ``T.fork) (el (i+1)) l.t r.t, pr, l.isOpen || r.isOpen⟩, j)
  | 2 =>
    let (t,j) := parseT a H (i+2)
    ({ t with t := mkApp2 (mkConst ``T.step) (el (i+1)) t.t }, j)
  | 3 =>
    let n := a[i+3]!
    let tl := (List.range n).foldr (fun k acc => mkApp3 (mkConst ``TL.cons) (el (i+4+2*k)) (nat (i+5+2*k)) acc)
      (mkConst ``TL.nil)
    let (t,j) := parseT a H (i+4+2*n)
    ({ t with t := mkApp4 (mkConst ``T.cone) (el (i+1)) (nat (i+2)) tl t.t }, j)
  | _ =>
    let (n,s) := H[a[i+1]!]!
    (⟨mkApp (mkConst ``T.hole) (mkRawNatLit s), mkConst n, true⟩, i+2)
def nats (s : String) : Array Nat := Id.run do
  let mut r := #[]
  let mut v := 0
  let mut on := false
  for c in s.toList do
    if c.isDigit then v := v*10 + (c.toNat-48); on := true
    else if on then r := r.push v; v := 0; on := false
  if on then r := r.push v
  return r
def addCov (n : Name) (S : Nat) (o : Out) (ty : Expr := mkApp (mkConst ``Cov) (mkRawNatLit S)) : CoreM Unit := do
  let s := mkRawNatLit S
  let rf := mkApp2 (mkConst ``Eq.refl [levelOne]) (mkConst ``Bool) (mkConst ``Bool.true)
  let v := if o.isOpen then mkApp5 (mkConst ``sound1) (mkConst ``con) o.t s rf o.p
    else mkApp4 (mkConst ``sound0) (mkConst ``con) o.t s rf
  addDecl <| .thmDecl { name := n, levelParams := [], type := ty, value := v }
def modName (j : Nat) : Name := `F7.Star.M ++ s!"m{j}".toName
/-- `#f7_module j "file"` declares `F7.Star.M.mj : Cov s` for the state `s` stored in the file -/
elab "#f7_module " j:num f:str : command => liftCoreM do
  let L := ((← IO.FS.readFile f.getString).splitOn "\n").toArray
  let n := L[0]!.toNat!
  let mut H : Array (Name × Nat) := #[]
  let nm := modName j.getNat
  for k in [0:n] do
    let S := spread L[1+2*k]!
    let c := nm ++ s!"c{k}".toName
    addCov c S (parseT (nats L[2+2*k]!) H 0).1
    H := H.push (c,S)
  addCov nm (spread L[1+2*n]!) (parseT (nats L[2+2*n]!) H 0).1
/-- the root of the tree, using one theorem per module -/
elab "#f7_top " f:str : command => liftCoreM do
  let L := ((← IO.FS.readFile f.getString).splitOn "\n").toArray
  let n := L[0]!.toNat!
  let H := (Array.range n).map fun k => (modName k, spread L[1+k]!)
  addCov `F7.Star.root (spread L[1+n]!) (parseT (nats L[2+n]!) H 0).1 (mkApp (mkConst ``Cov) (mkConst ``S0))
end F7.Star
