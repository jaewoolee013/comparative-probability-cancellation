import Sound
import Normalize
import Distinct
namespace F7
/-- This implication and the certificate soundness lemma require no native evaluation. -/
theorem conditionalWidth (h : Cover init) : Width 7 :=
  distinctWidth ⟨upperEvents (upper h),lowerEvents⟩
#print axioms conditionalWidth
#print axioms shardSound
#print axioms lowerEvents
end F7
