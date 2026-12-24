import Papers.WP.Proof.Critical.OriginalComplex.Cluster
import Papers.WP.Proof.V5.ShortCurves.Proofs.ConnectedCollar.WholeTuple
import Papers.WP.Proof.Critical.JointPoissonLimit
import Papers.WP.Proof.Critical.CriticalPrimitiveLengthSpectrum
import Papers.WP.Proof.Critical.ComplexShortConfigurationsFullStatement

/-! Faithful v5 critical statements without the unsupported global cusped
SegmentClassics input. These are theorem initializations, not reused proofs.
The paper's local peripheral-loop/cusp-excursion argument remains to be proved.
All actual curves, metric quotient objects, cut compatibility, multiplicities,
point measures and canonical pants decorations retain their public meanings. -/
noncomputable section
universe u v w z
namespace WP.V5.Task2.ShortCurves
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.PantsCluster
open WP.External.ShortBorderedLoopGeometry WP.External.ShortLoopStraighteningGeometry
open WP.External.ShortBorderedPeripheralGeometry WP.External.ShortBorderedSingleCurveGeometry
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.Critical MeasureTheory Filter Set
open scoped _root_.Topology ENNReal Classical BigOperators

/-- The actual cusped tuple intersection bound of Appendix I. No global
cusped segment separation is assumed. The common constant precedes all genera,
cusp counts, metrics and tuples, and unordered pairs are summed once. -/
theorem cusped_tuple_intersection_bound
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
    (AC : AmbientCurveCompatibility A T) (r : ℕ) (L : ℝ) (hL : 0 < L) :
    ∃ C : ℕ, ∀ g n : ℕ, WP.Stable g n →
      ∀ X : G.Moduli g n (fun _ => 0), ∀ γ : Fin r → H.Primitive g n X,
      Function.Injective γ → (∀ i, H.simple (γ i)) →
      (∀ i, H.length (γ i) ≤ L) →
      (∀ i j : Fin r, i ≠ j →
        (((A.model g n X).curves.trace (A.primitiveEquiv g n X (γ i))) ∩
          ((A.model g n X).curves.trace (A.primitiveEquiv g n X (γ j)))).Finite) ∧
      (∑ i : Fin r, ∑ j ∈ Finset.univ.filter (fun j : Fin r => i < j),
        Nat.card {p : (A.model g n X).surface.Point //
          p ∈ (A.model g n X).curves.trace (A.primitiveEquiv g n X (γ i)) ∩
            (A.model g n X).curves.trace (A.primitiveEquiv g n X (γ j))}) ≤ C := by
  exact WP.V5.Stage1.ConnectedCollar.cusped_tuple_intersection_bound_proof A T AC r L hL

/-- The whole literal v5 complex-short-configurations statement. All three
expectation conclusions and the actual measurable majorants remain outputs.
No global cusped SegmentClassics, recording count estimate, or limit law is
assumed as an argument. -/
theorem critical_complex_without_global_segment
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
    (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (MI : MirzakhaniIntegration G H T) (c : ℝ) (hc : 0 < c) :
    FullComplexShortConfigurationsConclusion A T c := by
  exact WP.V5.Stage1.OriginalComplex.original_critical_complex A T AC Cuts MI c hc

/-- Source Lemma I.4, initialized on the actual two spectra and their genuine
vague topology. The local new cusped intersection proof is an unfinished proof
obligation, not a strengthened global classical premise. -/
theorem critical_skeleton_without_global_segment
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
    (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (MI : MirzakhaniIntegration G H T) (RG : MulticurveRestrictionGeometry G H T)
    (c : ℝ) (hc : 0 < c) (n : ℕ → ℕ)
    (hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop (𝓝 c)) :
    CriticalJointPoissonLimit T n c := by
  exact WP.V5.Stage1.OriginalIntersections.original_critical_skeleton A T AC Cuts MI RG c hc n hn

/-- Source Theorem 14.10, with all primitive unoriented geodesics, the actual
canonical two-cusp pants kernel, independent PPP intensities, vague convergence
and its Laplace functional. The unsupported global SegmentClassics field and
its dependent tuple-companion parameter are absent. -/
theorem critical_cluster_without_global_segment
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
    (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (F : Family.{u,w}) (D : DeformationClassics F) (U : UniquenessClassics F)
    (FB : ∀ s, PrimitiveBoundaryClassics (F.model s) (F.boundary s))
    (FL : ∀ s, BorderedLoopStraighteningClassics (F.model s) (F.boundary s))
    (FP : ∀ s, BorderedPeripheralClassics (F.model s) (F.boundary s))
    (FS : ∀ s, BorderedSingleCurveBoundaryClassics (F.model s) (F.boundary s))
    (MI : MirzakhaniIntegration G H T) (RG : MulticurveRestrictionGeometry G H T)
    (c : ℝ) (hc : 0 < c) (n : ℕ → ℕ)
    (hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop (𝓝 c)) :
    WP.Critical.PantsCluster.CriticalPhysicalClusterLimit H F D FB FL
      WP.Topology.PlanarJordan.classics WP.Topology.PlanarRegions.classics FP FS n c := by
  exact WP.V5.Stage1.OriginalComplex.original_critical_cluster A T AC Cuts F D U FB FL FP FS MI RG c hc n hn

end WP.V5.Task2.ShortCurves
