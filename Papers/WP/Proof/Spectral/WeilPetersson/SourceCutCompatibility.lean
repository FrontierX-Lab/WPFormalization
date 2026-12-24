import Papers.WP.Proof.Spectral.WeilPetersson.SourceSpectralAdapters
import Papers.WP.Proof.External.ShortActualCutRealizationGeometry

/-! Pointwise classical compatibility missing from numeric cusp incidence.
This relates the literal W-labeled ends and the existing actual cut pieces.
No curve tuple is selected or counted and no probabilistic fact is a field. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Task2.CriticalMoving.Wrappers
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
open WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local.WPSource
universe u v w z
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : WP.V5.Local.Joint.CompleteAmbient A} {B : WP.V5.Local.Joint.SourceBundle A hc}
  (W : ClassicalWPSource B) (T : MulticurveTopology.{u,v,w,z} G H)
  (Cuts : ActualCutRealizationData A T hc)

/-- Together with T.planarSide_iff, actual cut genera, AC and the component
partition, this pins H.planarSide to the SAME source-labeled geometric ends.
The cutoff may depend on the actual tuple; no uniform estimate is asserted. -/
structure LabelledCutEndCompatibility : Prop where
  end_incidence : ∀ {g n r : ℕ} (hs : WP.Stable g n) (o : T.Orbit g n r)
    (X : G.Moduli g n (fun _ => 0)) (κ : Fin r → H.Primitive g n X)
    (hκ : T.orbitMem o X κ) (j : Fin n),
    let C := (W.typeData g n hs).sourceCusps X
    ∃ Y : ℝ, C.atlas.height (C.labels j) ≤ Y ∧
      ∀ p : Cusps.Cylinder (C.atlas.height (C.labels j)), Y < p.val.2 →
        labelledCuspTail C j p ∈ B.pointIsometry g n hs X ''
          (((Cuts.cut o X κ hκ).piece ((T.cut o).cuspVertex j)).point ''
            intrinsicInterior ((Cuts.cut o X κ hκ).piece ((T.cut o).cuspVertex j)).model)

end WP.V5.Task2.CriticalMoving.Wrappers
