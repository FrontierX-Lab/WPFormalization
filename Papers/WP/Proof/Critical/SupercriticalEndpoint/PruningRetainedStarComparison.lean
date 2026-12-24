import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningComponentVariance
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRetainedStarEnergy
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRetainedStarUpper
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRetainedStarWindow

/-! The retained star and original surface count sandwich below one quarter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
open scoped UpperHalfPlane MatrixGroups BigOperators ENNReal

namespace WP.V5.Stage1.PruningRetainedStarComparison

open Set MeasureTheory WP.External WP.RandomGeometry.PlanarCut WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.PreassignedCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Stage1.RetainedCapBudget WP.V5.Stage1.PruningCutTreeBasic
open WP.V5.Stage1.PruningComponentMass WP.V5.Stage1.PruningRetainedStarLower
open WP.V5.Stage1.PruningComponentVariance
open WP.V5.Stage1.PruningRetainedStarUpper WP.V5.Stage1.PruningRetainedStarWindow
open WP.V5.Stage1.PruningAttachment WP.V5.Stage1.ActualLowSpaceJ
open WP.V5.Stage1.NativeRetainedStar WP.V5.Stage1.ActualCoreMean
open WP.V5.Stage1.ActualNativeCoreTrace WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.ComplexStar WP.V5.Spectral.RawLowSpace
open WP.V5.Spectral.SupercriticalStar WP.V5.DenseSpectral.ActualDualEnergy

/-- The mass coefficient in (Q.11) with one numerical absolute constant. -/
def pruningComparisonMass (Λ b γ depth τ K : ℝ) : ℝ :=
  (1 - 400 * Λ / γ) / (1 + 400 * b) -
    400 * depth * Λ * (τ⁻¹ + K / (b * γ))

/-- The energy coefficient in (Q.13) with the same absolute constant. -/
def pruningComparisonEnergy (δ b γ τ K L : ℝ) : ℝ :=
  (1 + Real.sqrt (400 * τ * K / (b * γ)) +
    Real.sqrt ((400 * (1 + δ / (b * γ))) * L)) ^ 2

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "M" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance comparisonDiscrete : DiscreteTopology l.group := source_lift_discrete (M).surface l
local instance comparisonFree : IsCancelSMul l.group ℍ := source_lift_free (M).surface l
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X κ)
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)

variable (p : Fin (T.cut o).components → ℍ)
  (hp : ∀ c, p c ∈ cutOpen l.group
    (cutClasses (BorderedGeometry.surface (A.model g n X)) (AC.complete_domain g n X)
      (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X κ)))
  (U : Fin k → Finset (Fin (T.cut o).components)) (b τ : ℝ)

local notation "trimmed" => actualTrimmedAmbient l.group F b
local notation "E" => retainedSourceEdges A T AC o X κ l p U trimmed b τ
local notation "component" => componentIndex (T.cut o) U E
local notation "m" => fun v => Measure.real (nativeMaskedMeasure A T AC o X κ l p b v) univ
local notation "m₀" => nativeRetainedRootMass A T AC o X κ l p U b τ
local notation "m★" => nativeRetainedLeafMass A T AC o X κ l p U b τ
local notation "κ★" => nativeRetainedConductance A T AC o X κ l p U b τ

set_option maxHeartbeats 2500000 in
-- The original Q.9 bounds, variance, and physical min–max all use the same cut.
/-- The deterministic Q.14 comparison on the physical retained star.
The original branch area, path depth and piece gaps give the required
mass and energy comparisons for the full original low spectral window. -/
theorem retained_star_count_sandwich
    (hY : ∀ c, sourceImage M hc l F (p c) = (R c).point '' intrinsicInterior (R c).model)
    (root : Fin (T.cut o).components) (hside : ∀ i, (T.cut o).IsSide i (U i))
    (hroot : ∀ i, root ∉ U i)
    (hnest : ∀ i ∈ E, ∀ j ∈ E, ¬ U i ⊂ U j) (hm₀ : 0 < m₀)
    (δ γ depth K : ℝ) (hb : 0 < b) (hδ : 0 ≤ δ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hdepth : ∀ v (q : (graph (T.cut o)).Walk root v), q.IsPath → (q.length : ℝ) ≤ depth)
    (hτ : 0 < τ) (hK : 0 ≤ K)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹) (htrim : δ ≤ b / 4)
    (hlen : ∀ i, H.length (κ i) ≤ δ)
    (harea : ∀ i, (∑ v ∈ U i, (R v).model.surface.area univ) ≤
      ENNReal.ofReal (2 * Real.pi * K))
    (hgap : ∀ c, originalNeumannVarianceGap (pieceGroup l.group F (p c))
      (pieceDomain l.group F (p c)) (pieceDomain_interior_nonempty l.group F (p c) (hp c)) γ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (hnoncompact : ¬ IsCompact (univ : Set (ActualPDE.Surface l.group)))
    (Λ : ℝ) (hΛ : 0 ≤ Λ) (hΛ₄ : Λ < 1 / 4)
    (ha : 0 < pruningComparisonMass Λ b γ depth τ K) :
    let L := originalAttachmentGramNorm (T.cut o) U E component m
      (fun i => conductance (H.length (κ i)) (physicalTrimmingRadius (H.length (κ i)) b))
    (starPositiveCount m₀ m★ κ★ Λ : ℝ≥0∞) ≤
      ActualOperator.lowEnergyMeasure l.group hG {i | i.val ≤ Λ} ∧
    ActualOperator.lowEnergyMeasure l.group hG {i | i.val ≤ Λ} ≤
      (starPositiveCount m₀ m★ κ★
        (pruningComparisonEnergy δ b γ τ K L * Λ /
          pruningComparisonMass Λ b γ depth τ K) : ℝ≥0∞) := by
  classical
  let : IsFiniteMeasure (ActualPDE.surfaceArea l.group) :=
    ⟨lt_top_iff_ne_top.mpr (source_lift_finite_area (M).surface hc l)⟩
  let L := originalAttachmentGramNorm (T.cut o) U E component m
    (fun i => conductance (H.length (κ i)) (physicalTrimmingRadius (H.length (κ i)) b))
  let J := rawOriginalRetainedComponentJ A T AC o X κ l p hp U b τ hG Λ
  let aΛ := pruningComparisonMass Λ b γ depth τ K
  let BΛ := pruningComparisonEnergy δ b γ τ K L
  dsimp only
  have hdepth₀ : 0 ≤ depth := (Nat.cast_nonneg _).trans
    (root_side_count_le_path_depth (T.cut o) U hside (T.cut_connected o)
      root hroot depth hdepth root)
  have hlen' (i : Fin k) : H.length (κ i) < b := by linarith [hlen i]
  have hF : ∀ c ∈ F, Classes.length l.group c < b := by
    intro c hc'
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hc'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
    change Classes.length l.group (primitiveEquiv (M).surface hc (M).curves l
      (A.primitiveEquiv g n X (κ i))) < b
    rw [primitiveEquiv_length, A.length_eq]
    exact hlen' i
  refine ⟨retained_star_count_le_original_spectrum A T AC Cuts o X κ hκ l
    p hp hY U b τ root hb.le hsmall hlen' hside hroot hnest hm₀ hG hnoncompact Λ hΛ hΛ₄, ?_⟩
  have hpos := actual_selected_masses_conductances_pos A T AC o X κ l p U b τ hlen'
  obtain ⟨e, hbasic⟩ := original_q9_on_raw_low_window A T AC Cuts o X κ hκ l p hp hY
    b hb hlen' hsmall hG γ hγ hγ₁ hgap
  have hBΛ : 0 ≤ BΛ := sq_nonneg _
  refine actual_low_count_le_star_of_comparison l.group hG m₀ m★ κ★ hm₀ hpos.1 hpos.2
    Λ aΛ BΛ hΛ ha hBΛ J ?_ ?_
  · intro f
    let hf := rawWindow_smooth l.group hG Λ f
    let u := hf.2.toLp f.val
    let a := ambientCoreMeanMap A T AC o X κ l p hp b u
    let Q := (energy l.group hG u).toReal
    have hmass := (hbasic Λ hΛ f).1
    have hvariance := original_retained_component_variance_le_from_basic A T AC Cuts o X κ hκ l
      p hp hY e U hside root hroot depth hdepth b γ τ K hb hτ hK hsmall hlen' harea
      hG f.val hf (hbasic Λ hΛ f) hnest
    have henergy := (raw_complete_energy_bound (A := A) (X := X) (l := l) hG Λ hΛ f).2
    change aΛ * ‖u‖ ^ 2 ≤ complexStarMass m₀ m★ (J f)
    rw [show J f = _ from rawOriginalRetainedComponentJ_apply A T AC o X κ l p hp U b τ hG Λ f]
    exact original_retained_star_mass_lower_from_bounds A T AC Cuts o X κ hκ l p hp U b τ
      hY root hF hside hroot hnest a (‖u‖ ^ 2) Q γ depth K Λ hb hγ hdepth₀ hτ hK
      ENNReal.toReal_nonneg hmass hvariance henergy
  · intro f
    let u := (rawWindow_smooth l.group hG Λ f).2.toLp f.val
    have hsmallB := original_retained_star_energy_le_from_basic A T AC Cuts o X κ hκ l
      p hp hY e U hside root hroot b δ γ τ K hb hδ hγ hτ hK hsmall htrim hlen harea
      hG f.val (rawWindow_smooth l.group hG Λ f) (hbasic Λ hΛ f) hnest
    have hL : 0 ≤ L := norm_nonneg _
    have h₁ : 2 * ((2 * Real.pi * K * τ) * (10 / (b * γ))) ≤ 400 * τ * K / (b * γ) := by
      calc
        _ = (40 * Real.pi) * (τ * K / (b * γ)) := by ring
        _ ≤ 400 * (τ * K / (b * γ)) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (by positivity)
        _ = _ := by ring
    have h₂ : (40 * (1 + δ / (b * γ))) * L ≤ (400 * (1 + δ / (b * γ))) * L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hL
    have hcoeff :
        (1 + Real.sqrt (2 * ((2 * Real.pi * K * τ) * (10 / (b * γ)))) +
          Real.sqrt ((40 * (1 + δ / (b * γ))) * L)) ^ 2 ≤ BΛ := by
      unfold BΛ pruningComparisonEnergy
      apply pow_le_pow_left₀ (by positivity) _ _
      exact add_le_add (add_le_add le_rfl (Real.sqrt_le_sqrt h₁)) (Real.sqrt_le_sqrt h₂)
    change complexStarEnergy κ★ (J f) ≤ BΛ * (energy l.group hG u).toReal
    have hJ := rawOriginalRetainedComponentJ_apply A T AC o X κ l p hp U b τ hG Λ f
    change J f = _ at hJ
    rw [hJ]
    exact hsmallB.trans (mul_le_mul_of_nonneg_right hcoeff ENNReal.toReal_nonneg)

end WP.V5.Stage1.PruningRetainedStarComparison
