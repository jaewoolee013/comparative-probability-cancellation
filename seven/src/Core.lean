import Std
set_option linter.unusedVariables false
namespace F7
structure V where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int
  g : Int
deriving Repr, DecidableEq, BEq
def zero : V := ⟨0,0,0,0,0,0,0⟩
def neg (x : V) : V := ⟨-x.a,-x.b,-x.c,-x.d,-x.e,-x.f,-x.g⟩
def add (x y : V) : V :=
  ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d,x.e+y.e,x.f+y.f,x.g+y.g⟩
def scale (k : Nat) (x : V) : V :=
  ⟨k*x.a,k*x.b,k*x.c,k*x.d,k*x.e,k*x.f,k*x.g⟩
@[inline] def dot (p x : V) : Int :=
  p.a*x.a+p.b*x.b+p.c*x.c+p.d*x.d+p.e*x.e+p.f*x.f+p.g*x.g
def digit (i n : Nat) : Int := Int.ofNat (i / n % 3) - 1
def tern (j : Nat) : V :=
  ⟨digit j 1,digit j 3,digit j 9,digit j 27,digit j 81,digit j 243,digit j 729⟩
def dir (i : Nat) : V := if i < 1093 then tern (1094+i) else neg (tern (1+i))
def tab := (Array.range 2186).map dir
def vec (i : Nat) : V := tab[i]?.getD zero
def init : List Nat := [0,2,8,26,80,242,728,1094,1098,1110,1146,1254,1578]
def flip (i : Nat) := i+1093
def trits (x : V) := [x.a,x.b,x.c,x.d,x.e,x.f,x.g].all fun t => -1 ≤ t && t ≤ 1
def legal (x : V) := trits x && x != zero

structure Cone (P : V → Prop) : Prop where
  domain : ∀ x, P x → legal x = true
  positive : ∀ i ∈ init, P (vec i)
  total : ∀ x, legal x = true → P x ∨ P (neg x)
  asymm : ∀ x, P x → ¬P (neg x)
  closed : ∀ x y, P x → P y → legal (add x y) = true → P (add x y)

def Represents (P : V → Prop) := ∃ p : V, ∀ x, P x → 0 < dot p x
abbrev Term := V × Nat
def combine : List Term → V
  | [] => zero
  | (v,k)::r => add (scale k v) (combine r)
def Valid (P : V → Prop) (l : List Term) := ∀ t ∈ l, P t.1 ∧ 0 < t.2
def Cancel (P : V → Prop) (n : Nat) :=
  ∃ l : List Term, l ≠ [] ∧ l.length ≤ n ∧ Valid P l ∧ combine l = zero
def Suffices (n : Nat) := ∀ P, Cone P → ¬ Represents P → Cancel P n
def ExactWidth (n : Nat) := Suffices n ∧ ∀ k, k < n → ¬ Suffices k

-- A compiled decoder is checked separately against the ternary definitions.
def byte (s : ByteArray) (i : Nat) : Nat :=
  let x := s[i]?.getD 1 |>.toNat
  if x < 13 then x-1 else x-2
@[inline] def rd (s : ByteArray) (i : Nat) := byte s i + 126 * byte s (i+1)
def bit (i : Nat) := (1:Nat) <<< i
def marked (m i : Nat) : Bool := m.testBit i
def done (m : Nat) : Bool :=
  let full := (1 <<< 1093) - 1
  ((m ||| (m >>> 1093)) &&& full) == full
-- Each instruction appends one justified sum to a mask. Zero signals failure.
def derive (s : ByteArray) : Nat → Nat → Nat → Nat
  | 0, _, m => m
  | n+1, off, m =>
    let a := rd s off
    let b := rd s (off+2)
    let c := rd s (off+4)
    if c < 2186 && marked m a && marked m b && add (vec a) (vec b) == vec c then
      derive s n (off+6) (m ||| bit c)
    else 0

structure Rule where
  i : Nat
  l : Nat
  r : Nat
def rules (s : ByteArray) (m : Nat) : Nat → Nat → Array Rule → Option (Array Rule × Nat)
  | 0, off, arr => some (arr,off)
  | n+1, off, arr =>
    let i := rd s off
    let nl := rd s (off+2)
    let o := off+4+6*nl
    let nr := rd s o
    let l := derive s nl (off+4) (m ||| bit i)
    let r := derive s nr (o+2) (m ||| bit (flip i))
    if i < 1093 && l != 0 && r != 0 then
      rules s m n (o+2+6*nr) (arr.push ⟨i,l,r⟩)
    else none
def weights (s : ByteArray) (o : Nat) : V :=
  ⟨rd s o,rd s (o+2),rd s (o+4),rd s (o+6),rd s (o+8),rd s (o+10),rd s (o+12)⟩
def sat (p : V) (path : List V) : Bool := path.all fun d => decide (0 < dot p d)
def cert (s : ByteArray) (m : Nat) : Nat → Nat → Option (List Term)
  | 0, _ => some []
  | k+1, o =>
    let i := rd s o
    let a := rd s (o+2)
    if marked m i && 0 < a then
      (cert s m k (o+4)).map fun rest => (vec i,a)::rest
    else none
def failLeaf (s : ByteArray) (m k o : Nat) :=
  match cert s m k o with
  | some l => if combine l == zero then o+4*k else 0
  | none => 0
def play (s : ByteArray) (arr : Array Rule) : Nat → Nat → Nat → List V → Nat
  | 0, _, _, _ => 0
  | fuel+1, o, m, path =>
    let h := rd s o
    if h == 0 then
      if done m && sat (weights s (o+2)) path then o+16 else 0
    else if h ≤ 7 then failLeaf s m h (o+2)
    else match arr[h-8]? with
      | none => 0
      | some r =>
        let mid := play s arr fuel (o+2) (m ||| r.l) (vec r.i :: path)
        if mid == 0 then 0
        else play s arr fuel mid (m ||| r.r) (vec (flip r.i) :: path)
def mask : List Nat → Nat
  | [] => 0
  | i::t => bit i ||| mask t
def stage (s : ByteArray) (o : Nat) (ids : List Nat) : Nat :=
  let n := rd s o
  let m := derive s n (o+2) (mask ids)
  let pos := o+2+6*n
  if m == 0 then 0 else
    match rules s m (rd s pos) (pos+2) #[] with
    | none => 0
    | some (arr,start) => play s arr 150 start m (ids.map vec)
def outer (s : ByteArray) : Nat → Nat → List Nat → Nat
  | 0, _, _ => 0
  | f+1, o, ids =>
    let h := rd s o
    if h == 0 then stage s (o+2) ids
    else if h ≤ 1093 then
      let mid := outer s f (o+2) ((h-1)::ids)
      if mid == 0 then 0 else outer s f mid (flip (h-1)::ids)
    else 0
def check (ids : List Nat) (s : String) : Bool :=
  (ids.all fun i => decide (i < 2186)) && (outer s.toUTF8 400 0 ids != 0)
end F7
