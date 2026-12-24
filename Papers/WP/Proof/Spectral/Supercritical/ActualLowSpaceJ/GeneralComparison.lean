import Papers.WP.Proof.Spectral.Supercritical.ActualLowSpaceJ.GeneralCount
import Papers.WP.Proof.Spectral.Supercritical.RetainedGraphTrial.GeneralLower
import Papers.WP.Proof.Spectral.V5FiniteAreaSpectralStatements

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w z
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.Stage1.ActualLowSpaceJ
open WP.V5.Stage1.ActualRetainedJNorm WP.V5.Stage1.RetainedGraphTrial
open WP.V5.Spectral.RawLowSpace
open WP.V5.Stage1.RetainedCapBudget WP.V5.Stage1.NativeRetainedStar
open WP.V5.DenseSpectral.ActualDualEnergy
open WP.RandomGeometry WP.Critical WP.V5.DenseGeometry
open WP.V5.Stage1.OriginalCollarEnergy WP.V5.Stage1.ActualRetainedMeanMass
open WP.V5.Stage1.ActualWeightedCoreTrace
open WP.V5.Stage1.OriginalNativeSidePairs WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Stage1.ActualCoreMean
open WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.ActualNativeCoreTrace WP.V5.Stage1.OriginalNativeMassPartition WP.V5.Stage1.OriginalNativeBoundarySlots MeasureTheory Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _=>0))
  (κ : Fin k→H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))
local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance generalComparisonDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance generalComparisonFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS" => PrimitiveTransport.mappedFiniteCut_simple (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HS₀
local notation "HD" => PrimitiveTransport.mappedFiniteCut_disjoint (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HD₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀


variable [IsFiniteMeasure (ActualPDE.surfaceArea l.group)]

omit [IsFiniteMeasure (ActualPDE.surfaceArea l.group)] in
/-- The two inequalities (M.3) on the same finite-area quotient and native
retained star. The compact branch uses the classical absence of essential
spectrum below one quarter on the given compact quotient. -/
theorem actual_retained_star_spectral_count_sandwich
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) = (R c).point '' intrinsicInterior (R c).model)
    (side : Fin k → Finset (Fin (T.cut o).components))
    (hside : ∀ i, (T.cut o).IsSide i (side i)) (hgen : ∀ i, (T.cut o).SideGenus (side i) 0)
    (root : Fin (T.cut o).components) (hrootpos : 0 < (T.cut o).genus root)
    (K : ℝ) (hK : 0 ≤ K)
    (hdepth : ∀ v (w : (PlanarCut.graph (T.cut o)).Walk root v), w.IsPath → (w.length : ℝ) ≤ K)
    (areaBound : ℝ) (ha₀ : 0 ≤ areaBound)
    (ha : ∀ i, ((T.cut o).edgeVertex (i, 0) = root ∨ (T.cut o).edgeVertex (i, 1) = root) →
      nativeSideMass A T AC o X κ l p (side i) univ ≤ areaBound)
    (τ b : ℝ) (hτ : 0 < τ) (hb₀ : 0 < b) (hb : ∀ i, H.length (κ i) < b)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (hiso : ∀ i ∈ retainedSourceEdges A T AC o X κ l p side
      (actualTrimmedAmbient l.group F b) b τ, side i = {PlanarCut.childEnd (T.cut o) side i})
    (hparent : ∀ i ∈ retainedSourceEdges A T AC o X κ l p side
      (actualTrimmedAmbient l.group F b) b τ, PlanarCut.parentEnd (T.cut o) side i = root)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hgap : ∀ i, originalNeumannVarianceGap (pieceGroup l.group F (p i))
      (pieceDomain l.group F (p i)) (pieceDomain_interior_nonempty l.group F (p i) (hp i)) γ)
    (hcompactSpectrum : IsCompact (univ : Set (OrbitSurface l.group)) →
      PartialSpectral.essentialRealSpectrum (ActualOperator.laplacian l.group hG) ∩ Iio (1 / 4 : ℝ) = ∅)
    (Λ : ℝ) (hΛ₄ : Λ < 1 / 4)
    (hbracket : 0 < Real.sqrt ((1 - 52 * Λ / γ) / (1 + 4 * b)) -
      Real.sqrt ((2 * K / τ + 4 * K * (10 * areaBound / (b * γ))) * Λ)) :
    let m₀ := nativeRetainedRootMass A T AC o X κ l p side b τ
    let m := nativeRetainedLeafMass A T AC o X κ l p side b τ
    let kap := nativeRetainedConductance A T AC o X κ l p side b τ
    let a := (Real.sqrt ((1 - 52 * Λ / γ) / (1 + 4 * b)) -
      Real.sqrt ((2 * K / τ + 4 * K * (10 * areaBound / (b * γ))) * Λ)) ^ 2
    let Bstar := (1 + Real.sqrt (2 * τ * (10 * areaBound / (b * γ)))) ^ 2
    let N := ActualOperator.lowEnergyMeasure l.group hG {e | e.val ≤ Λ}
    (WP.V5.Spectral.SupercriticalStar.starPositiveCount m₀ m kap Λ : ℝ≥0∞) ≤ N ∧
      N ≤ (WP.V5.Spectral.SupercriticalStar.starPositiveCount m₀ m kap (Bstar * Λ / a) : ℝ≥0∞) := by
  let : IsFiniteMeasure (ActualPDE.surfaceArea l.group) :=
    ⟨lt_top_iff_ne_top.mpr (source_lift_finite_area (B).surface hc l)⟩
  have hEss : PartialSpectral.essentialRealSpectrum (ActualOperator.laplacian l.group hG) ∩
      Iio (1 / 4 : ℝ) = ∅ := by
    by_cases hC : IsCompact (univ : Set (OrbitSurface l.group))
    · exact hcompactSpectrum hC
    · rw [(ActualOperator.finite_area_noncompact_spectrum l.group hG hC).2.1,
        Ici_inter_Iio, Ico_self]
  dsimp only
  by_cases hΛ : 0 < Λ
  · exact ⟨actual_retained_star_count_le_of_essential_subquarter A T AC Cuts o X κ hκ l
        p hp hY side hside hgen root hrootpos b τ hb₀.le hb hsmall hiso hparent hG hEss Λ hΛ hΛ₄,
      actual_low_count_le_retained_star_of_depth_and_area A T AC Cuts o X κ hκ l
        p hp hY side hside hgen root hrootpos K hK hdepth areaBound ha₀ ha τ b hτ hb₀ hb hsmall
        hiso hparent hG γ hγ hγ₁ hgap Λ hΛ.le hbracket⟩
  · have hN : ActualOperator.lowEnergyMeasure l.group hG {e | e.val ≤ Λ} = 0 := by
      simp only [PointPrefix.actual_lowEnergy_prefix_eq_point l.group hG Λ hΛ₄,
        Ioc_eq_empty_of_le (le_of_not_gt hΛ), measure_empty]
    have hStar (m₀ : ℝ) {r : ℕ} (m kap : Fin r → ℝ) :
        WP.V5.Spectral.SupercriticalStar.starPositiveCount m₀ m kap Λ = 0 := by
      unfold WP.V5.Spectral.SupercriticalStar.starPositiveCount
      rw [Finset.card_eq_zero]
      apply Finset.filter_eq_empty_iff.mpr
      intro i _ hi
      exact hΛ (hi.1.trans_le hi.2)
    rw [hN, hStar]
    simp only [Nat.cast_zero, zero_le, and_self]

end WP.V5.Stage1.ActualLowSpaceJ
