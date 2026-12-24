import Papers.WP.Proof.Local.GenuineCutFamily.Family
import Papers.WP.Proof.External.GenuineChildCutDisintegration

/-! Own assembly: the actual full finite-cut family is produced internally,
then supplied to the ONE separately approved generic invariant cutting law.
No paper rooted-carrier expansion or measurable raw selector is asserted. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.ReindexedCut
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.Local.WPSource WP.V5.Local.CoreMarking WP.V5.CutComponentFamily WP.V5.CutCoreDictionary
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.GenuineChildCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable {Theory:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} Theory}
  {H:HyperbolicCurveGeometry.{u,v,w} G} (A:AmbientRealization H) (hcA:CompleteAmbient A)
  {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB) (S0:ClassicalBorderedSlices W0)
  {g n r:ℕ} (D0:MulticurveCutData n r) (W:ℝ)
  (beta:∀X:G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
    (chosenSourceLift (A.model g n X).surface).group)
  (st:∀c,WP.Stable (D0.genus c) (D0.boundaryCount c))

/-- The full existing integration target is inhabited by the OWN actual
component construction and the exact approved generic classical composition.
ONE family and ONE whole descriptor isomorphism per actual tuple precede all
observables. The resulting observable sum and inner integral are measurable;
no measurability of the arbitrary pointwise selector itself is claimed. -/
theorem actual_genuine_child_integration (hg:WP.Stable g n) :
    GenuineChildCutIntegrationTarget A hcA beta D0 W W0 S0 st hg:=by
  intro hLabels h11 h20 hConnected hEuler
  obtain ⟨F,hF⟩:=exists_actual_pointwise_family A hcA W0 S0 D0 W beta st hg
  refine ⟨F,hF,?_⟩
  exact GenuineChildCut.Classical.genuine_child_cut_disintegration
    A hcA beta D0 W W0 S0 st hg hLabels h11 h20 hConnected hEuler F hF

end WP.V5.ReindexedCut
