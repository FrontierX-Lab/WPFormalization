import Papers.WP.Proof.Critical.ActualNonsimpleSupport.PrintedCarrier
import Papers.WP.Proof.Geometry.CoherentSL.SourceWithLift

/-! The original normalized carrier of Appendix N. Its labels and
filling are on the same original marked cut used for WP integration. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set
open scoped Classical UpperHalfPlane MatrixGroups

universe u v w

namespace WP.V5.Stage1.NonsimpleArea
open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.Stage1.CarrierSourceExistence WP.V5.CutFillingPrimitive
open WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.CutComponentFamily
open WP.Geometry.HyperbolicModel FiniteCut WP.Geometry.HyperbolicCusps

/-- The actual normalized carrier used in the orbital record. Each
inherited cusp is labeled by its original ambient cusp and each positive
circle by its own cut half-side, including coincident ambient waists.
The chosen original primitive genuinely fills this very cut component. -/
theorem original_normalized_carrier_on_actual_cut_canonical
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) (hcA : CompleteAmbient A)
    {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB)
    {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (β : Fin n ≃ ParabolicCuspClass (chosenAmbientWPLift W0 g n X).group)
    (hStable : Stable g n) (γ : (A.model g n X).curves.Primitive)
    (hNonsimple : ¬ SimpleTrace (A.model g n X) γ) :
    let B := A.model g n X
    let l := chosenAmbientWPLift W0 g n X
    ∃ q : StarRecord B (hcA g n X) l β,
      let D := recordDescriptor B (hcA g n X) l q.catalogue q.simple q.disjoint β
      let Q := recordPiece B (hcA g n X) l q.catalogue q.simple q.disjoint β q.root
      let Y := Q.point '' intrinsicInterior Q.model
      let m := Q.model.negativeEuler
      MinimalCarrierImage B γ Y ∧
      1 ≤ m ∧ m = 2 * Q.model.genus + Q.model.cusps + Q.model.boundaries - 2 ∧
      Nonempty (Fin Q.model.cusps ≃ {j : Fin n // D.cuspVertex j = q.root}) ∧
      (∃ e : Fin Q.model.boundaries ≃ {p : Fin q.catalogue.card × Fin 2 // D.edgeVertex p = q.root},
        ∀ i : Fin Q.model.boundaries,
          let c := sourceCurve B (hcA g n X) l (nativeEdges B (hcA g n X) l q.catalogue)
            (e i).val.1
          Q.primitiveProjection (Q.boundary.curve i) = c ∧
          Q.model.curves.length (Q.boundary.curve i) = B.curves.length c ∧
          0 < B.curves.length c) ∧
      ∃ a : Q.model.curves.Primitive,
        Q.primitiveProjection a = γ ∧
        Q.model.curves.trace a ⊆ intrinsicInterior Q.model ∧
        FullFilling Q.model Q.boundary a :=
  original_normalized_carrier_on_actual_cut A hcA W0 X β hStable γ hNonsimple

end WP.V5.Stage1.NonsimpleArea
