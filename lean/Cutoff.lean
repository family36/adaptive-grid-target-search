import CutMass
import CutCover

/-! The joint short-completion bound and the stopping-process corollary. -/

namespace Cutoff
universe u

theorem cutoff : CutoffClaim.{u} := by
  intro n K δ h Ω m μ hμ p v
  exact conditional v h (v.integrated h (geometry h))

theorem corollaryM : MClaim.{u} := dichotomy cutoff

#print axioms Cutoff.Process.Record.complete
#print axioms Cutoff.mass_of_many
#print axioms Cutoff.combine_bound
#print axioms Cutoff.Valid.integrated
#print axioms Cutoff.cutoff
#print axioms Cutoff.corollaryM

end Cutoff
