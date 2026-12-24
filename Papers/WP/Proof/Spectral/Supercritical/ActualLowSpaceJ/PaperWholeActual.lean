import Papers.WP.Proof.Spectral.Supercritical.ActualLowSpaceJ.PaperWholeComparison
import Papers.WP.Proof.Spectral.ActualCuspSpectrumExclusion

/-! Finite-area spectral exclusion in the retained-star comparison on the original cut. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open scoped UpperHalfPlane MatrixGroups BigOperators ENNReal
namespace WP.V5.Stage1.ActualLowSpaceJ
open WP.V5.Stage1.ActualRetainedJNorm WP.V5.Stage1.RetainedGraphTrial
open WP.V5.Spectral.RawLowSpace WP.V5.Spectral.SupercriticalStar
open WP.V5.Stage1.RetainedCapBudget WP.V5.Stage1.NativeRetainedStar
open WP.V5.DenseSpectral.ActualDualEnergy
open WP.RandomGeometry WP.Critical WP.V5.DenseGeometry
open WP.V5.Stage1.OriginalCollarEnergy WP.V5.Stage1.ActualRetainedMeanMass
open WP.V5.Stage1.ActualWeightedCoreTrace
open WP.V5.Stage1.OriginalNativeSidePairs WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Stage1.ActualCoreMean
open WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.ActualNativeCoreTrace WP.V5.Stage1.OriginalNativeMassPartition
open WP.V5.Stage1.OriginalNativeBoundarySlots MeasureTheory Set WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
  (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))
local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance paperWholeActualDiscrete : DiscreteTopology l.group :=
  source_lift_discrete (B).surface l
local instance paperWholeActualFree : IsCancelSMul l.group ℍ :=
  source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "F" =>
  cutClasses (BorderedGeometry.surface (A.model g n X)) hc
    (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)

set_option maxHeartbeats 3800000 in
-- Identify the geometric lift and the closed graph in the same dependent family.
/-- The comparison on the original cut, using the canonical closed-graph Laplacian.
Finite area supplies spectral exclusion even on a compact quotient. -/
theorem actual_original_retained_star_comparison_complete
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) = (R c).point '' intrinsicInterior (R c).model)
    (side : Fin k → Finset (Fin (T.cut o).components))
    (hside : ∀ i, (T.cut o).IsSide i (side i)) (hgen : ∀ i, (T.cut o).SideGenus (side i) 0)
    (root : Fin (T.cut o).components) (hrootpos : 0 < (T.cut o).genus root)
    (K : ℝ) (hK : 0 ≤ K)
    (hdepth : ∀ v (w : (PlanarCut.graph (T.cut o)).Walk root v), w.IsPath → (w.length : ℝ) ≤ K)
    (areaConstant : ℝ) (hAreaConstant : 0 ≤ areaConstant)
    (ha : ∀ i, ((T.cut o).edgeVertex (i, 0) = root ∨ (T.cut o).edgeVertex (i, 1) = root) →
      (∑ v ∈ side i, (R v).model.surface.area univ).toReal ≤ areaConstant * K)
    (τ δ b : ℝ) (hτ : 0 < τ) (hb₀ : 0 < b) (hδ : δ < b)
    (hlen : ∀ i, H.length (κ i) ≤ δ)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (hiso : ∀ i ∈ retainedSourceEdges A T AC o X κ l p side
      (actualTrimmedAmbient l.group F b) b τ, side i = {PlanarCut.childEnd (T.cut o) side i})
    (hparent : ∀ i ∈ retainedSourceEdges A T AC o X κ l p side
      (actualTrimmedAmbient l.group F b) b τ, PlanarCut.parentEnd (T.cut o) side i = root)
    (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hgap : ∀ i, originalNeumannVarianceGap (pieceGroup l.group F (p i))
      (pieceDomain l.group F (p i)) (pieceDomain_interior_nonempty l.group F (p i) (hp i)) γ)
    :
    let hG := ActualOperator.closedDifferentialGraph_singleValued l.group
    let m₀ := nativeRetainedRootMass A T AC o X κ l p side b τ
    let m := nativeRetainedLeafMass A T AC o X κ l p side b τ
    let kap := nativeRetainedConductance A T AC o X κ l p side b τ
    let mass := fun v : Fin (T.cut o).components =>
      (ConvexDomain.canonicalArea (pieceGroup l.group F (p v)) (pieceDomain l.group F (p v))
        ((closedPieceAmbientMap l.group F (p v)) ⁻¹' actualTrimmedAmbient l.group F b)).toReal
    let area := fun v : Fin (T.cut o).components => ((R v).model.surface.area univ).toReal
    let κedge := fun i : Fin k => conductance (H.length (κ i))
      (physicalTrimmingRadius (H.length (κ i)) b)
    ∃ T₀ : ℝ, 0 ≤ T₀ ∧ T₀ ≤ 10 * areaConstant * K / (b * γ) ∧
      (∀ Λ : ℝ, Λ < 1 / 4 →
        let α := Real.sqrt ((1 - 52 * Λ / γ) / (1 + 52 * b))
        let bracket := α - Real.sqrt ((2 * K / τ + 4 * K * T₀) * Λ)
        0 < α → 0 < bracket →
        let N := ActualOperator.lowEnergyMeasure l.group hG {e | e.val ≤ Λ}
        let Bstar := (1 + Real.sqrt (2 * τ * T₀)) ^ 2
        (starPositiveCount m₀ m kap Λ : ℝ≥0∞) ≤ N ∧
          N ≤ (starPositiveCount m₀ m kap (Bstar * Λ / bracket ^ 2) : ℝ≥0∞)) ∧
      (∀ v, (1 - 3 * b / Real.pi) * area v ≤ mass v ∧ mass v ≤ area v) ∧
      (∀ i, δ ≤ b / 4 → H.length (κ i) / Real.pi ≤ κedge i ∧
        κedge i ≤ (H.length (κ i) / Real.pi) * (1 + 4 * δ / b)) := by
  let : IsFiniteMeasure (ActualPDE.surfaceArea l.group) :=
    ⟨lt_top_iff_ne_top.mpr (source_lift_finite_area (B).surface hc l)⟩
  let hG := ActualOperator.closedDifferentialGraph_singleValued l.group
  refine actual_original_retained_star_comparison A T AC Cuts o X κ hκ l p hp hY
    side hside hgen root hrootpos K hK hdepth areaConstant hAreaConstant ha τ δ b
    hτ hb₀ hδ hlen hsmall hiso hparent hG γ hγ hγ₁ hgap ?_
  intro _
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  exact (not_le_of_gt (show x < (1 / 4 : ℝ) from hx.2))
    (ActualOperator.actual_essentialRealSpectrum_subset_quarter_ray l.group hG hx.1)

end WP.V5.Stage1.ActualLowSpaceJ
