import Papers.WP.Proof.Local.DisjointCarriers.PrescribedWPChildFibreOriginalChildren
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedWPMarkedWindow
import Papers.WP.Proof.Local.DisjointCarriers.SewnPieceBoundaryReadout
import Papers.WP.Proof.Local.DisjointCarriers.MarkedFactorySignedWall
import Papers.WP.Proof.Local.DisjointCarriers.MarkedCutFactoryTransport
import Papers.WP.Proof.Local.DisjointCarriers.SewnPieceCuspReadout
import Papers.WP.Proof.Local.DisjointCarriers.SewnMarkedBoundaryReadout
import Papers.WP.Proof.Local.DisjointCarriers.PlacedPrescribedBoundaryAxis

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
open Set
open scoped UpperHalfPlane MatrixGroups BigOperators

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.Local.CutTree WP.V5.Local.CutNielsen WP.V5.ActualCutFibre
open WP.V5.Local.CoreCover WP.V5.Local.BorderedSource WP.V5.GenuineChildCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (hc : CompleteAmbient A)
  {S : SourceBundle A hc} (W₀ : ClassicalWPSource S) (Slices : ClassicalBorderedSlices W₀)
  {g n r : ℕ} (D : MulticurveCutData n r) (st : ∀ i, Stable (D.genus i) (D.boundaryCount i))

open WP.V5.CutComponentFamily WP.V5.Stage1.OriginalMarkedCut
open WP.V5.Local.BasedCarrier WP.V5.Spectral.ConjugateExponentProof
open WP.V5.ReindexedCut WP.V5.Local.CosetUnfolding
open FiniteCut FiniteCut.MarkedCut FiniteCut.GlobalFactory

/-- Cutting the original sewn WP point reads back the prescribed marked
child tuple. One original factory placement supplies every cusp and
positive cuff of each child. -/
theorem exists_original_wp_window_with_reindexed_children
    (hg : Stable g n)
    (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
      ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
    (hLabels : SourceLabelsAgree A hc β W₀ hg)
    (hAtlas : ClassicalMarkedCuffBoundaryAtlas) (hConn : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c : Fin D.components, D.genus c) + r + 1 = g + D.components)
    (root : Fin D.components) (x : PositiveLengths r) (τ : Fin r → ℝ)
    (W : ℝ) (hW : ∀ e, x.val e ≤ W)
    (Y : PieceTuple (G := G) D x.val) :
    ∃ (p : ActualPoint A hc β D W) (a : (actualDescriptor A hc β D W p).Isomorphism D)
      (hLength : actualLengths A hc β D W p = x),
      ∀ c, ReindexedPieceIdentification A hc β D W W₀ Slices st p a c
        ((hLength.symm ▸ Y) (a.vertexEquiv c)) := by
  exact exists_original_wp_window_with_reindexed_children_of_original_children A hc W₀ Slices D st
    hg β hLabels hConn hEuler root x τ W hW Y

end WP.V5.Stage1.DisjointCarriers
