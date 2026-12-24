import Papers.WP.Proof.Local.RadialBallMeasure
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBrownianPlanePublishedLifetime
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualCLGCanonicalTangent

/-! Radial density passes from the original normalized snake to the canonical plane. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped Topology ENNReal NNReal unitInterval

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open WP.V5.Brownian WP.V5.Brownian.TangentCoding WP.V5.Brownian.BC
open WP.V5.MeasuredGeometry WP.V5.Brownian.BC.WPQStarClassCoupling
open WP.V5.Brownian.AnalyticClosure WP.V5.Local.Statements
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1800000 in
-- The two code quotients on a matching window have different carriers and natural volumes.
theorem planeDensity_of_matched_window (r Λ : ℝ≥0) (hΛ : 0 < (Λ : ℝ))
    (A B : ℝ) (hA : 0 ≤ A) (hAB : A < B) (hB : B ≤ (Λ : ℝ) ^ 4)
    (w : LifetimeLabelPaths) (p : NonnegativeProperPlanePaths)
    (hr : radialLaw (scaledUnitSphere Λ hΛ w).toPointedMeasured ≪ (volume : Measure ℝ)) :
    let T := (Λ : ℝ) ^ 4
    let e := dilatedPath T ((Λ : ℝ) ^ 2) w.1
    let z := dilatedPath T Λ w.2
    let X := p.val.val.1
    let Z := p.val.val.2
    ((∀ u ∈ Icc 0 T, 0 ≤ e u) ∧ X 0 = 0 ∧
      (∀ u ∈ finiteEndWindows T A B, e u = X (tangentTime T A u)) ∧
      sInf (e '' Icc A B) = sInf (X '' (Iic (B-T) ∪ Ici A)) ∧
      (∀ u ∈ finiteEndWindows T A B, z u = Z (tangentTime T A u)) ∧
      CLGChainLocalization T (pow_pos hΛ 4).le r A B e z X Z) → p ∈ planeDensityEvent r := by
  intro T e z X Z h
  obtain ⟨he, hX0, hLife, hMiddle, hLabel, hLocal⟩ := h
  obtain ⟨a,b,c,d,ha0,hac,hc,hd,hdb,hb,hFin,hInf,hlFinite,hlPlane⟩ := hLocal
  have hX : ∀ u, 0 ≤ X u := p.property
  have hMatch := measured_tangent_window_match_of_localized_chains hA hAB hB hc hd
    (ha0.trans hac) (hdb.trans hb) hac hdb ha0 r e z X Z
    he hX hX0 hLife hMiddle hLabel hlFinite hlPlane
  have hT : 0 ≤ T := (pow_pos hΛ 4).le
  have hz : Continuous z := continuous_dilatedPath T Λ w.2 w.2.continuous
  let F := (finiteCodePointedMeasured T hT e z hz).toPointedMeasured
  let Y := (labelledPlane p.val).toPointedMeasured
  have hD : RootedMeasuredIsometry (scaledUnitSphere Λ hΛ w).toPointedMeasured F :=
    dilated_finite_code_rooted_measured_isometry Λ hΛ w.1 w.2 w.1.continuous w.2.continuous
  have hIso : RootedMeasuredIsometry (closedBallSpace F r) (closedBallSpace Y r) :=
    measured_tangent_rooted_balls_of_code_distances F Y r (realFiniteCodeProjection T hT e z)
      (planeCodeProjection X Z) (continuous_realFiniteCodeProjection T hT e z hz).measurable
      (continuous_planeCodeProjection X Z Z.continuous).measurable
      T a b ha0 (hac.trans_lt (hc.trans_lt (hAB.trans_le (hd.trans hdb)))) hb
      rfl rfl rfl rfl (realFiniteCodeProjection_onto T hT e z)
      (planeCodeProjection_surjective X Z) hFin hInf hMatch.1 hMatch.2
  change (radialLaw Y).restrict (Iic (r : ℝ)) ≪ _
  rw [← radialLaw_ball, ← radialLaw_iso hIso, radialLaw_ball, ← radialLaw_iso hD]
  exact Measure.absolutelyContinuous_restrict.trans hr

theorem canonical_plane_density_event (hMin : PublishedBrownianMinimumDistanceLaw)
    (r : ℝ≥0) (hr : 0 < r) :
    ∀ᵐ w ∂(originalCLGPlaneLaw actual_radialWiener_escapes).toMeasure,
      w ∈ planeDensityEvent r := by
  let P := (originalCLGPlaneLaw actual_radialWiener_escapes).toMeasure
  change planeDensityEvent r ∈ ae P
  rw [mem_ae_iff_prob_eq_one (measurableSet_planeDensityEvent r)]
  apply le_antisymm prob_le_one
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨Λ, hΛ, hSource⟩ := actual_CLG_canonical_lifetime_source actual_radialWiener_escapes
    actual_native_clgLifetimeTripletDensity r hr ε hε
  have hΛ' : 0 < (Λ : ℝ) := hΛ
  obtain ⟨Q, hQ, hS, hP, A, B, hA, hAB, hB, hMass⟩ := hSource Λ hΛ' le_rfl
  have hs : MeasurePreserving Prod.fst Q normalizedFiniteSnakeLaw.toMeasure :=
    ⟨measurable_fst, hS⟩
  have heq : P (planeDensityEvent r) = Q (Prod.snd ⁻¹' planeDensityEvent r) := by
    rw [← Measure.map_apply measurable_snd (measurableSet_planeDensityEvent r), hP]
  rw [heq, ← tsub_le_iff_right]
  refine hMass.trans (measure_mono_ae ?_)
  filter_upwards [hs.quasiMeasurePreserving.ae (scaled_sphere_radial_ac hMin Λ hΛ')]
    with w hw
  exact planeDensity_of_matched_window r Λ hΛ' A B hA hAB hB w.1 w.2 hw

/-- Simultaneous radial absolute continuity on the genuine two-sided Brownian plane. -/
theorem original_plane_radial_ac (hMin : PublishedBrownianMinimumDistanceLaw) :
    ∀ᵐ w ∂(originalCLGPlaneLaw actual_radialWiener_escapes).toMeasure,
      PlaneRadialAbsoluteContinuity w := by
  have h (n : ℕ) := canonical_plane_density_event hMin ((n : ℝ≥0) + 1) (by positivity)
  filter_upwards [ae_all_iff.mpr h] with w hw
  let ν := radialLaw (labelledPlane w.val).toPointedMeasured
  change ν ≪ (volume : Measure ℝ)
  intro s hs
  have hz (n : ℕ) : ν (s ∩ Iic (((n : ℝ≥0) + 1 : ℝ≥0) : ℝ)) = 0 := by
    rw [← Measure.restrict_apply' measurableSet_Iic]
    exact hw n hs
  refine measure_mono_null ?_ (measure_iUnion_null hz)
  intro x hx
  obtain ⟨n, hn⟩ := exists_nat_gt x
  exact mem_iUnion.mpr ⟨n, hx, mem_Iic.mpr (by push_cast; linarith)⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
