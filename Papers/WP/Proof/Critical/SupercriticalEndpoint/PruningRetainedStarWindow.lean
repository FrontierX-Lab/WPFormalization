import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningComponentMass
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRetainedStarLower
import Papers.WP.Proof.Spectral.Supercritical.ActualLowSpaceJ.RawMap

/-! The original low spectral window maps to the same retained star as the
physical trial. The mass decomposition uses the actual masked cut areas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
open scoped UpperHalfPlane MatrixGroups BigOperators ENNReal

namespace WP.V5.Stage1.PruningRetainedStarWindow

open Set MeasureTheory WP.External WP.RandomGeometry WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.PreassignedCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.FermiCollar WP.V5.Stage1.RetainedCapBudget
open WP.V5.Stage1.PruningComponentMass WP.V5.Stage1.PruningRetainedStarLower
open WP.V5.Stage1.PruningRetainedGoodEvent WP.V5.Stage1.NativeRetainedStar
open WP.V5.Stage1.ActualCoreMean WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.ComplexStar WP.V5.Spectral.RawLowSpace

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance windowDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance windowFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X κ)
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
variable [IsFiniteMeasure (ActualPDE.surfaceArea l.group)]

variable (p : Fin (T.cut o).components → ℍ)
  (hp : ∀ c, p c ∈ cutOpen l.group
    (cutClasses (BorderedGeometry.surface (A.model g n X)) (AC.complete_domain g n X)
      (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X κ)))
  (U : Fin k → Finset (Fin (T.cut o).components)) (b tau : ℝ)

local notation "K" => actualTrimmedAmbient l.group F b
local notation "E" => retainedSourceEdges A T AC o X κ l p U K b tau
local notation "C" => componentIndex (T.cut o) U E
local notation "μ" => fun v => Measure.real (nativeMaskedMeasure A T AC o X κ l p b v) univ
local notation "m₀" => nativeRetainedRootMass A T AC o X κ l p U b tau
local notation "m★" => nativeRetainedLeafMass A T AC o X κ l p U b tau

/-- The upper trial map uses the original masked core means, then the
weighted means over the entire high-edge components. -/
def rawOriginalRetainedComponentJ
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (Λ : ℝ) : rawWindow l.group hG Λ →ₗ[ℂ] (Option (Fin (E).card) → ℂ) :=
  (componentAverage C μ).comp ((ambientCoreMeanMap A T AC o X κ l p hp b).comp
    ((windowPlusConstant l.group hG Λ).subtype.comp (rawToWindow l.group hG Λ)))

theorem rawOriginalRetainedComponentJ_apply
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (Λ : ℝ) (f : rawWindow l.group hG Λ) :
    rawOriginalRetainedComponentJ A T AC o X κ l p hp U b tau hG Λ f =
      componentAverage C μ
        (ambientCoreMeanMap A T AC o X κ l p hp b
          ((rawWindow_smooth l.group hG Λ f).2.toLp f.val)) := rfl

set_option maxHeartbeats 1500000 in
-- The finite sums are over the same caller's native area masks.
include hp in
omit [IsFiniteMeasure (ActualPDE.surfaceArea l.group)] in
/-- The mass of each label fiber is the actual native retained-star mass. -/
theorem original_retained_component_fiber_mass
    (hY : ∀ c, sourceImage B hc l F (p c) = (R c).point '' intrinsicInterior (R c).model)
    (root : Fin (T.cut o).components) (hlength : ∀ c ∈ F, Classes.length l.group c < b)
    (hside : ∀ i, (T.cut o).IsSide i (U i)) (hroot : ∀ i, root ∉ U i)
    (hnest : ∀ i ∈ E, ∀ j ∈ E, ¬ U i ⊂ U j) :
    (∑ v ∈ Finset.univ.filter (fun v => C v = none), (μ) v) = m₀ ∧
      ∀ j : Fin (E).card,
        (∑ v ∈ Finset.univ.filter (fun v => C v = some j), (μ) v) = m★ j := by
  classical
  have hroot' (i : Fin k) (_ : i ∈ E) : root ∉ U i := hroot i
  have hdisj := disjoint_retained_sides (T.cut o) U E hside root hroot' hnest
  have hnone : Finset.univ.filter (fun v => C v = none) = Finset.univ \ (E).biUnion U := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_biUnion]
    constructor
    · intro h ⟨i, hi, hv⟩
      obtain ⟨j, rfl⟩ := selectedEdge_surjective E i hi
      have hs := componentIndex_side (T.cut o) U E hdisj j v hv
      rw [h] at hs
      cases hs
    · intro h
      exact componentIndex_center (T.cut o) U E v (fun i hi hv => h ⟨i, hi, hv⟩)
  let area (v : Fin (T.cut o).components) :=
    ConvexDomain.canonicalArea (pieceGroup l.group F (p v)) (pieceDomain l.group F (p v))
      ((closedPieceAmbientMap l.group F (p v)) ⁻¹' K)
  have hμ (v : Fin (T.cut o).components) : (μ) v = (area v).toReal :=
    nativeMaskedMeasure_mass A T AC o X κ l p b v
  constructor
  · have hm := native_retained_central_component_mass_eq A T AC Cuts o X κ hκ l
      p hp hY U root b tau hlength hside hroot hnest
    change (∑ v ∈ centralHighVertices (T.cut o) E root, (area v).toReal) = m₀ at hm
    rw [centralHighVertices_eq_complement (T.cut o) U E (T.cut_connected o) hside
      root hroot'] at hm
    simpa only [hnone, hμ] using hm
  · intro j
    have hsome : Finset.univ.filter (fun v => C v = some j) = U (selectedEdge E j) := by
      ext v
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
        componentIndex_eq_some_iff (T.cut o) U E hdisj j v
    simp only [hsome, hμ]
    have hfinite (v : Fin (T.cut o).components) : area v ≠ ⊤ := by
      let := nativeMaskedMeasure_finite A T AC o X κ l p hp b v
      rw [← show nativeMaskedMeasure A T AC o X κ l p b v univ = area v by
        rw [nativeMaskedMeasure, Measure.restrict_apply_univ]]
      exact measure_ne_top _ _
    exact (ENNReal.toReal_sum (fun v _ => hfinite v)).symm

/-- Orthogonal decomposition of the piece mean mass on the precise
original spectral window and with the literal retained-star weights. -/
theorem original_retained_raw_mass_decomposition
    (hY : ∀ c, sourceImage B hc l F (p c) = (R c).point '' intrinsicInterior (R c).model)
    (root : Fin (T.cut o).components) (hlength : ∀ c ∈ F, Classes.length l.group c < b)
    (hside : ∀ i, (T.cut o).IsSide i (U i)) (hroot : ∀ i, root ∉ U i)
    (hnest : ∀ i ∈ E, ∀ j ∈ E, ¬ U i ⊂ U j)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (Λ : ℝ) (f : rawWindow l.group hG Λ) :
    let a := ambientCoreMeanMap A T AC o X κ l p hp b
      ((rawWindow_smooth l.group hG Λ f).2.toLp f.val)
    let J := rawOriginalRetainedComponentJ A T AC o X κ l p hp U b tau hG Λ f
    (∑ v, (μ) v * ‖a v‖ ^ 2) = complexStarMass m₀ m★ J +
      ∑ j, ∑ v ∈ Finset.univ.filter (fun v => C v = j), (μ) v * ‖a v - J j‖ ^ 2 := by
  classical
  dsimp only
  rw [rawOriginalRetainedComponentJ_apply]
  rw [component_mass_variance_complex C μ]
  simp only [complexStarMass, Fintype.sum_option]
  obtain ⟨h₀, hLeaves⟩ := original_retained_component_fiber_mass A T AC Cuts o X κ hκ l
    p hp U b tau hY root hlength hside hroot hnest
  simp only [h₀, hLeaves]

set_option maxHeartbeats 1400000 in
include hp in
omit [IsFiniteMeasure (ActualPDE.surfaceArea l.group)] in
/-- The (Q.11) coefficient for the physical retained star. The exact
    mass of each component fiber supplies the star weight. -/
theorem original_retained_star_mass_lower_from_bounds
    (hY : ∀ c, sourceImage B hc l F (p c) = (R c).point '' intrinsicInterior (R c).model)
    (root : Fin (T.cut o).components) (hlen : ∀ c ∈ F, Classes.length l.group c < b)
    (hside : ∀ i, (T.cut o).IsSide i (U i)) (hroot : ∀ i, root ∉ U i)
    (hnest : ∀ i ∈ E, ∀ j ∈ E, ¬ U i ⊂ U j)
    (a : Fin (T.cut o).components → ℂ) (N Q γ depth K₀ Λ : ℝ)
    (hb : 0 < b) (hγ : 0 < γ) (hdepth : 0 ≤ depth) (hτ : 0 < tau) (hK₀ : 0 ≤ K₀)
    (hQ : 0 ≤ Q)
    (hmass : N ≤ (1 + 4 * b) * (∑ v, (μ) v * ‖a v‖ ^ 2) + (52 / γ) * Q)
    (hvariance : (∑ j, ∑ v ∈ Finset.univ.filter (fun v => C v = j),
      (μ) v * ‖a v - componentAverage C μ a j‖ ^ 2) ≤
        depth * (2 / tau + 4 * (2 * Real.pi * K₀) * (10 / (b * γ))) * Q)
    (henergy : Q ≤ Λ * N) :
    ((1 - 400 * Λ / γ) / (1 + 400 * b) -
      400 * depth * Λ * (tau⁻¹ + K₀ / (b * γ))) * N ≤
        complexStarMass m₀ m★ (componentAverage C μ a) := by
  have hm : N ≤ (1 + 400 * b) * (∑ v, (μ) v * ‖a v‖ ^ 2) + 400 * γ⁻¹ * Q := by
    refine hmass.trans (add_le_add ?_ ?_)
    · refine mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg ?_)
      exact fun v _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    · exact mul_le_mul_of_nonneg_right (by rw [div_eq_mul_inv]; gcongr; norm_num) hQ
  have hpoly : 2 / tau + 4 * (2 * Real.pi * K₀) * (10 / (b * γ)) ≤
      400 * (tau⁻¹ + K₀ / (b * γ)) := by
    calc
      _ = 2 * tau⁻¹ + (80 * Real.pi) * (K₀ / (b * γ)) := by ring
      _ ≤ 400 * tau⁻¹ + 400 * (K₀ / (b * γ)) := add_le_add
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
        (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (by positivity))
      _ = _ := by ring
  have hv := hvariance.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hdepth) hQ)
  have h := averaged_mass_lower_complex C μ a N Q 400 b γ depth tau K₀ Λ (by norm_num)
    hb hγ hdepth hτ hK₀ hm henergy (by simpa only [mul_left_comm depth 400, mul_assoc] using hv)
  obtain ⟨h₀, hLeaves⟩ := original_retained_component_fiber_mass A T AC Cuts o X κ hκ l
    p hp U b tau hY root hlen hside hroot hnest
  simpa only [complexStarMass, Fintype.sum_option, h₀, hLeaves] using h

end WP.V5.Stage1.PruningRetainedStarWindow
