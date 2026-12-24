import Papers.WP.Proof.Geometry.CoherentSL.Primitive
import Papers.WP.Proof.V5.ShortCurves.Proofs.CollarLifted.NativeRegularity

noncomputable section
universe u
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation Set
open WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel

/-- Pointwise coherent lift of any actual discrete torsion-free native state.
This neither prescribes peripheral trace signs nor asserts measurable choice. -/
def surfaceLift (Γ : SurfaceGroup) : SL2Lift (Deck Γ) :=
  classicalLift (Deck Γ) Γ.property.2

/-- A complete-source choice uses the new ordinary lift input and the existing
independently classical CF2 proof of source torsion-freeness. This dependency
is kept separate from the standard-only generic compatibility bridges. -/
def chosenSourceLift (S : QuotientSurface.{u}) : SL2Lift (sourceDeck S) := by
  let : DiscreteTopology (sourceDeck S) := WP.V5.Stage1.CollarLifted.actual_sourceDeck_discrete S
  exact classicalLift (sourceDeck S) (WP.V5.Stage1.CollarLifted.actual_sourceDeck_torsionFree S)

/-- The old SL models are now available with proved normal discrete action. -/
theorem chosenSourceLift_discrete (S : QuotientSurface.{u}) :
    DiscreteTopology (chosenSourceLift S).group := source_lift_discrete S (chosenSourceLift S)

/-- Its free action is the original effective source action; the full SL
preimage containing -I is never used as a free group. -/
theorem chosenSourceLift_free (S : QuotientSurface.{u}) :
    IsCancelSMul (chosenSourceLift S).group ℍ := source_lift_free S (chosenSourceLift S)

end WP.V5.Stage1.CoherentLift
