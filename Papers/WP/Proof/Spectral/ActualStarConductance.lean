import Papers.WP.Proof.Spectral.Supercritical.ActualLowSpaceJ.PaperWholeActual

/-! Physical edge errors over the entire admissible parameter space. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Stage1.ActualLowSpaceJ

open scoped UpperHalfPlane MatrixGroups BigOperators ENNReal _root_.Topology
open Filter

universe u v w z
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
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift
open WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

/-- The filter has every admissible physical edge in its domain. Its only
limiting coordinate is the dimensionless ratio in the printed error. -/
theorem joint_conductance_uniform :
    let E := {x : ℝ × ℝ × ℝ // 0 < x.1 ∧ x.1 ≤ x.2.1 ∧ x.2.1 < x.2.2}
    let r (x : E) := x.val.2.1 / x.val.2.2
    let κ (x : E) := conductance x.val.1 (physicalTrimmingRadius x.val.1 x.val.2.2)
    let err (x : E) := κ x / (x.val.1 / Real.pi) - 1
    (∀ x : E, κ x = (x.val.1 / Real.pi) * (1 + err x) ∧
      κ x = x.val.1 / (Real.pi - 2 * Real.arctan
        (x.val.1 / Real.sqrt (x.val.2.2 ^ 2 - x.val.1 ^ 2)))) ∧
    Asymptotics.IsBigO (Filter.comap r (𝓝 0)) err r := by
  intro E r κ err
  constructor
  · intro x
    have h := x.property
    constructor
    · have hp : 0 < x.val.1 / Real.pi := div_pos h.1 Real.pi_pos
      dsimp only [err]
      rw [show 1 + (κ x / (x.val.1 / Real.pi) - 1) = κ x / (x.val.1 / Real.pi) by ring]
      exact (mul_div_cancel₀ _ hp.ne').symm
    · unfold κ conductance
      rw [fullResistance_at_trimming_complement _ _ h.1 (h.2.1.trans_lt h.2.2)]
  · refine Asymptotics.isBigO_iff.mpr ⟨4, ?_⟩
    have hr : Tendsto r (Filter.comap r (𝓝 0)) (𝓝 0) := Filter.tendsto_comap
    filter_upwards [hr.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))] with x hx
    obtain ⟨he,hd,hb⟩ := x.property
    have hδ := he.trans_le hd
    have hpos := hδ.trans hb
    have hsmall : x.val.2.1 ≤ x.val.2.2 / 4 := by
      have h := (div_lt_iff₀ hpos).mp hx
      linarith
    obtain ⟨hl,hu⟩ := actual_trimming_conductance_error _ _ _ he hd hsmall
    have hp := div_pos he Real.pi_pos
    have h0 : 0 ≤ err x := sub_nonneg.mpr ((le_div_iff₀ hp).mpr (by rw [one_mul]; exact hl))
    rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (show 0 ≤ r x from (div_pos hδ hpos).le)]
    change κ x / _ - 1 ≤ 4 * (x.val.2.1 / x.val.2.2)
    rw [sub_le_iff_le_add, div_le_iff₀ hp]
    exact hu.trans_eq (by ring)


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
local instance comparisonWithChambersDiscrete : DiscreteTopology l.group :=
  source_lift_discrete (B).surface l
local instance comparisonWithChambersFree : IsCancelSMul l.group ℍ :=
  source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "F" =>
  cutClasses (BorderedGeometry.surface (A.model g n X)) hc
    (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)

set_option maxHeartbeats 3800000 in
-- The lift, chamber areas, trimmed masses and spectrum depend on the same source cut.
/-- The original comparison with the physical chamber representatives supplied
by the cut itself. No model of a component or spectral exclusion is assumed. -/
theorem joint_retained_star :
    ∃ p : Fin (T.cut o).components → ℍ, ∃ hp : ∀ c, p c ∈ cutOpen l.group F,
      (∀ c, sourceImage B hc l F (p c) = (R c).point '' intrinsicInterior (R c).model) ∧
      (∀ c, ConvexDomain.canonicalArea (pieceGroup l.group F (p c))
        (pieceDomain l.group F (p c)) univ = (R c).model.surface.area univ) ∧
      ∀ (side : Fin k → Finset (Fin (T.cut o).components))
    (_hside : ∀ i, (T.cut o).IsSide i (side i)) (_hgen : ∀ i, (T.cut o).SideGenus (side i) 0)
    (root : Fin (T.cut o).components) (_hrootpos : 0 < (T.cut o).genus root)
    (K : ℝ) (_hK : 0 ≤ K)
    (_hdepth : ∀ v (w : (PlanarCut.graph (T.cut o)).Walk root v), w.IsPath → (w.length : ℝ) ≤ K)
    (areaConstant : ℝ) (_hAreaConstant : 0 ≤ areaConstant)
    (_ha : ∀ i, ((T.cut o).edgeVertex (i, 0) = root ∨ (T.cut o).edgeVertex (i, 1) = root) →
      (∑ v ∈ side i, (R v).model.surface.area univ).toReal ≤ areaConstant * K)
    (τ δ b : ℝ) (_hτ : 0 < τ) (_hb₀ : 0 < b) (_hδ : δ < b)
    (_hlen : ∀ i, H.length (κ i) ≤ δ)
    (_hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (_hiso : ∀ i ∈ retainedSourceEdges A T AC o X κ l p side
      (actualTrimmedAmbient l.group F b) b τ, side i = {PlanarCut.childEnd (T.cut o) side i})
    (_hparent : ∀ i ∈ retainedSourceEdges A T AC o X κ l p side
      (actualTrimmedAmbient l.group F b) b τ, PlanarCut.parentEnd (T.cut o) side i = root)
    (γ : ℝ) (_hγ : 0 < γ) (_hγ₁ : γ ≤ 1)
    (_hgap : ∀ i, originalNeumannVarianceGap (pieceGroup l.group F (p i))
      (pieceDomain l.group F (p i)) (pieceDomain_interior_nonempty l.group F (p i) (hp i)) γ),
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
  obtain ⟨p,hp,hY,hArea⟩ :=
    WP.V5.Stage1.SourceBranchArea.exists_original_native_area_family A T AC Cuts o X κ hκ l
  refine ⟨p,hp,hY,hArea,?_⟩
  exact actual_original_retained_star_comparison_complete A T AC Cuts o X κ hκ l p hp hY

end WP.V5.Stage1.ActualLowSpaceJ
