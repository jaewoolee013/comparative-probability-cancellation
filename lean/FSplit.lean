import FFast
namespace PFN
theorem chkP_node {B : Nat} {T K : List Nat} {p r : Nat} {ps rs : List Nat} {s c s1 s2 c0 c1 c2 : Nat}
    (e1 : s+p = s1) (e2 : s+2*p = s2) (k0 : 3*c = c0) (k1 : 3*c+1 = c1) (k2 : 3*c+2 = c2)
    (h1 : chkP B T K ps rs s1 c1 = true) (h2 : chkP B T K ps rs s2 c2 = true) (h0 : chkP B T K ps rs s c0 = true) :
    chkP B T K (p::ps) (r::rs) s c = true := by
  subst e1 e2 k0 k1 k2
  simp [chkP,h0,h1,h2]
end PFN
