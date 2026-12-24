import Papers.WP.Proof.Spectral.Funnel.Energy.K20HarnackActual
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.OriginalLeafResidualObservation

/-! Cuspidal exclusion for the original marked pants leaves using the proved Harnack bound. -/

noncomputable section
set_option autoImplicit false
universe u v w uT

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory WP.RandomGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.CoreMarking
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.CoreSL
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.IntrinsicULift WP.V5.Stage1.LeafNeighborhood
open WP.V5.PreassignedCut WP.V5.Stage1.PrimitiveTransport WP.V5.Stage1.CutNeighborhood
open WP.V5.ActualCutFibre WP.V5.CutCoreDictionary WP.V5.Stage1.NativePantsBoundaryPeriod
open WP.V5.Stage1.ReferenceCutModel WP.V5.Stage1.FiniteCutPantsModel
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open FiniteCut.IntrinsicBoundary ConvexDomain
open WP.V5.Spectral WP.V5.Spectral.FunnelModes WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.CriticalMatching WP.V5.Task2.CriticalMoving.Wrappers
open scoped UpperHalfPlane MatrixGroups ENNReal

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}

/-- Whole source K.4 residual conclusion on the original marked good
tuple. Physical leaf identifications and all simultaneous signed model
markings are extracted from the actual native cut. -/
theorem source_original_pants_leaf_K4_cuspidal_zero_direct
    (T : MulticurveTopology.{u, v, w, uT} G H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {B : SourceBundle A AC.complete_domain} {W : ClassicalWPSource B}
    (D : ClassicalBorderedSlices W)
    (M : HuangBorderedModuliFamily.{u, v, w} G) (N : NativeBorderedFamilySource D M)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (hGraph : SourceGraphCertificates W)
    (a η b : ℝ) (ha : 0 < a) (hη : 0 < η) (hab : a + η < b) :
    ∃ j c₀ K : ℝ, 0 < j ∧ 0 < c₀ ∧ 0 < K ∧
      ∀ (c : ℝ), 0 < c → c < c₀ → b * c ^ 2 ≤ 1 / 8 →
      ∀ (g n k : ℕ) (hs : WP.Stable g n) (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
        (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
        (leaf : Fin k → Fin (T.cut o).components), (∀ i, PantsLeafData (T.cut o) i (leaf i)) →
        let l := sourceLift W g n hs X
        let := sourceLift_discrete W g n hs X
        let := sourceLift_free W g n hs X
        let r := edgeResidualRadius g c
        let t := 1 / 4 - a * c ^ 2
        let X₀ := A.model g n X
        let F := cutClasses X₀.surface (AC.complete_domain g n X) X₀.curves l (physicalCut A X κ)
        (∀ i, a + η ≤ (1 / 4 - modelEnergy (H.length (κ i))) / c ^ 2 ∧
          (1 / 4 - modelEnergy (H.length (κ i))) / c ^ 2 ≤ b) →
        (¬ IsCompact (univ : Set (ActualPDE.Surface l.group))) →
        Module.finrank ℂ (actualWindowSpace l.group (hGraph g n hs X) t) = k →
        Real.sqrt k * (K * c ^ (-j) * Real.exp (-Real.sqrt (a + η) * c * r) / η) < 1 →
        (∀ (z : Fin k → ℍ), (∀ i, z i ∈ cutOpen l.group F) →
          (∀ i, sourceImage X₀ (AC.complete_domain g n X) l F (z i) =
            ((Cuts.cut o X κ hκ).piece (leaf i)).point ''
              intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model) →
          Function.Injective
            (jointNeighborhoodProjection l.group (fun _ => F) z (fun _ => r + 2))) →
        Cusps.cuspidalLowMeasure ((literalCuspData W hGraph).atlas g n hs X)
          (hGraph g n hs X) {e | e.val ≤ t} = 0 := by
  exact source_original_pants_leaf_K4_cuspidal_zero T AC Cuts D M N FF hs03
    positive_hyperbolic_eigenfunction_harnack hGraph a η b ha hη hab

end WP.V5.Stage1.LiteralCutTransplant
