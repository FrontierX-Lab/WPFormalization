import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualMarkedIntermediateWeakLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereGlobalGPBorel
import Papers.WP.Proof.Probability.V5ExpectedDistanceStability.WeakStability

/-! The untrimmed companion of (Y.13) on the literal strict finite marked
WP law. The raw and trimmed space use the same area point and distance. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Metric MeasureTheory ProbabilityTheory
open scoped Topology UpperHalfPlane NNReal ENNReal MatrixGroups

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open Common WP.V5.Brownian.BC.Geometry FiniteUniformRootMark FiniteMarkedBorel FiniteWPAreaLaw
open WP.V5.MeasuredGeometry WP.V5.MeasuredGeometry.CompactProper
open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType

local instance (F : ClassicalFiniteGeometrySource) (q : StrictMarkedCode) :
    DiscreteTopology (finiteMarkedLift F q).group :=
  CoherentLift.lift_discrete _ (finiteMarkedLift F q)

local instance (F : ClassicalFiniteGeometrySource) (q : StrictMarkedCode) :
    IsCancelSMul (finiteMarkedLift F q).group ℍ := by
  let := CoherentLift.native_free_of_torsionFree _ (markedGroup F q).property.2
  exact CoherentLift.lift_free _ (finiteMarkedLift F q)

local instance (F : ClassicalFiniteGeometrySource) (q : StrictMarkedCode) :
    Fintype (ParabolicCuspClass (finiteMarkedLift F q).group) := by
  let _ : Finite (ParabolicCuspClass (finiteMarkedLift F q).group) :=
    finite_parabolicCuspClass _ (finiteMarkedLift_area_ne_top F q)
  exact Fintype.ofFinite _

private def normalizedLengthScale (N : ℕ) : ℝ := (((N+1 : ℕ) : ℝ)^(1/4:ℝ))⁻¹
private theorem normalizedLengthScale_pos (N : ℕ) : 0 < normalizedLengthScale N :=
  inv_pos.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos N)) _)

private theorem strictMarkedLaw_probability (N : ℕ) (hN : 0 < N) :
    IsProbabilityMeasure (strictMarkedLaw N) := by
  apply (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mp
  rw [strictMarkedLaw_map_val N hN]
  exact markedCodeLaw_probability ⟨0,le_rfl,Real.pi_pos⟩ N hN

private def markedCofiniteGroup (F : ClassicalFiniteGeometrySource) (q : StrictMarkedCode) :
    CofiniteSurfaceGroup :=
  finiteCofiniteGroup F ⟨forgetMark q.val,q.property⟩

private theorem measurable_markedCofiniteGroup (F : ClassicalFiniteGeometrySource) :
    Measurable (markedCofiniteGroup F) :=
  (measurable_finiteCofiniteGroup F).comp
    ((measurable_forgetMark.comp measurable_subtype_coe).subtype_mk)

/-- Literal untrimmed unit-area class in the original quarter-power
distance scale, with the original strict mark as its area point. -/
def finiteMarkedNormalizedFullGPClass (F : ClassicalFiniteGeometrySource)
    (N : ℕ) (q : StrictMarkedCode) : CompleteFiniteGP :=
  toCompleteFiniteGP (originalSphereCompleteFiniteGP (markedCofiniteGroup F q) (finiteMarkedLift F q)
    (developedPoint F q) (normalizedLengthScale N) (normalizedLengthScale_pos N))

theorem measurable_finiteMarkedNormalizedFullGPClass (F : ClassicalFiniteGeometrySource) (N : ℕ) :
    Measurable (finiteMarkedNormalizedFullGPClass F N) :=
  measurable_originalSphereCompleteFiniteGP (markedCofiniteGroup F) (measurable_markedCofiniteGroup F)
    (finiteMarkedLift F) (developedPoint F) (measurable_developedPoint F) _ (normalizedLengthScale_pos N)

def finiteMarkedNormalizedFullGPLaw (F : ClassicalFiniteGeometrySource)
    (N : ℕ) (hN : 0 < N) : ProbabilityMeasure CompleteFiniteGP :=
  let _ : IsProbabilityMeasure (strictMarkedLaw N) := strictMarkedLaw_probability N hN
  ⟨(strictMarkedLaw N).map (finiteMarkedNormalizedFullGPClass F N),
    (Measure.isProbabilityMeasure_map_iff
      (measurable_finiteMarkedNormalizedFullGPClass F N).aemeasurable).mpr inferInstance⟩

/-- The untrimmed finite law indexed by the paper's (n+1) cusps. -/
def finiteMarkedPaperFullGPLaw (F : ClassicalFiniteGeometrySource)
    (n : ℕ) (hn : 1 < n) : ProbabilityMeasure CompleteFiniteGP :=
  finiteMarkedNormalizedFullGPLaw F (n-1) (by omega)

/-- Exact coefficient and full-area readout for the global GP law in (Y.13). -/
theorem finiteMarkedPaperFullGPLaw_toMeasure (F : ClassicalFiniteGeometrySource)
    (n : ℕ) (hn : 1 < n) :
    let s := (n : ℝ)^(-(1/4:ℝ))
    let hs := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega : 0 < n)) (-(1/4:ℝ))
    (finiteMarkedPaperFullGPLaw F n hn).toMeasure =
      (strictMarkedLaw (n-1)).map (fun q =>
        toCompleteFiniteGP (originalSphereCompleteFiniteGP (markedCofiniteGroup F q)
          (finiteMarkedLift F q) (developedPoint F q) s hs)) := by
  intro s hs
  change (strictMarkedLaw (n-1)).map (finiteMarkedNormalizedFullGPClass F (n-1)) = _
  congr 1
  funext q
  let X (a : Ioi (0 : ℝ)) := toCompleteFiniteGP (originalSphereCompleteFiniteGP
    (markedCofiniteGroup F q) (finiteMarkedLift F q) (developedPoint F q) a.val a.property)
  have hi : (n-1)+1 = n := by omega
  have he : normalizedLengthScale (n-1) = s := by
    dsimp [normalizedLengthScale, s]
    rw [hi, Real.rpow_neg (Nat.cast_nonneg n)]
  exact congrArg X (Subtype.ext he :
    (⟨normalizedLengthScale (n-1),normalizedLengthScale_pos (n-1)⟩ : Ioi (0 : ℝ)) =
      ⟨s,hs⟩)

private theorem original_mark_full_gp_distance_le (F : ClassicalFiniteGeometrySource)
    (N : ℕ) (q : StrictMarkedCode) :
    dist (finiteMarkedNormalizedFullGPClass F N q)
        (compactToCompleteFiniteGP (finiteMarkedNormalizedClass F N q)) ≤
      Real.sqrt (normalizedLengthScale N) := by
  exact original_sphere_full_area_rooted_gp_le_sqrt_scale (finiteMarkedLift F q).group
    (WP.Geometry.HyperbolicModel.OrbitSurface.projection (finiteMarkedLift F q).group (developedPoint F q))
    (finiteMarkedLift_area_ne_top F q) (normalizedLengthScale N) (normalizedLengthScale_pos N)

/-- The exact original untrimmed finite probability law has the same
weak rooted global GP limit as the compact projected law in (Y.13).
The two finite readouts share the original strict WP sample and mark. -/
theorem actual_finite_marked_full_gp_law_of_normalized_compact_limit
    (F : ClassicalFiniteGeometrySource) (ν : ProbabilityMeasure CompactGHP)
    (hCompact : Tendsto (fun n : ℕ => finiteMarkedNormalizedCompactLaw F (n+1) (by omega))
      atTop (𝓝 ν)) :
    Tendsto (fun n : ℕ => finiteMarkedNormalizedFullGPLaw F (n+1) (by omega))
      atTop (𝓝 (ν.map compactToCompleteFiniteGP)) := by
  let _ : MetricSpace CompactGHP := compactClassMetric
  let P (n : ℕ) := strictMarkedLaw (n+1)
  let _ (n : ℕ) : IsProbabilityMeasure (P n) := strictMarkedLaw_probability (n+1) (by omega)
  let X (n : ℕ) := compactToCompleteFiniteGP ∘ finiteMarkedNormalizedClass F (n+1)
  let Y (n : ℕ) := finiteMarkedNormalizedFullGPClass F (n+1)
  have hX (n : ℕ) : Measurable (X n) :=
    measurable_compactToCompleteFiniteGP.comp (measurable_finiteMarkedNormalizedClass F _)
  have hY (n : ℕ) : Measurable (Y n) := measurable_finiteMarkedNormalizedFullGPClass F _
  have hMap := ProbabilityMeasure.continuous_map lipschitz_compactToCompleteFiniteGP.continuous
  have hWeak := hMap.continuousAt.tendsto.comp hCompact
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro G hBound ⟨L,hLip⟩
  have hTest := (tendsto_iff_forall_lipschitz_integral_tendsto.mp hWeak) G hBound ⟨L,hLip⟩
  have hXLaw (n : ℕ) :
      ((finiteMarkedNormalizedCompactLaw F (n+1) (by omega)).map compactToCompleteFiniteGP).toMeasure =
        (P n).map (X n) := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact Measure.map_map measurable_compactToCompleteFiniteGP (measurable_finiteMarkedNormalizedClass F _)
  have hTest' : Tendsto (fun n => ∫ q, G (X n q) ∂P n) atTop
      (𝓝 (∫ z, G z ∂(ν.map compactToCompleteFiniteGP).toMeasure)) := by
    exact hTest.congr (fun n => by
      change (∫ z, G z ∂((finiteMarkedNormalizedCompactLaw F (n+1) (by omega)).map
        compactToCompleteFiniteGP).toMeasure) = ∫ q, G (X n q) ∂P n
      rw [hXLaw,integral_map (hX n).aemeasurable hLip.continuous.aestronglyMeasurable])
  have hS : Tendsto (fun n => Real.sqrt (normalizedLengthScale (n+1))) atTop (𝓝 0) := by
    have hN : Tendsto (fun n : ℕ => ((n+1+1 : ℕ):ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp (tendsto_add_atTop_nat 1))
    have hS : Tendsto (fun n => normalizedLengthScale (n+1)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp hN)
    simpa only [Real.sqrt_zero,Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hS
  have hDiff : Tendsto (fun n => (∫ q, G (Y n q) ∂P n) - ∫ q, G (X n q) ∂P n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => (L:ℝ) * Real.sqrt (normalizedLengthScale (n+1))) ?_ ?_
    · intro n
      have h := WP.Probability.ExpectedDistanceStability.integral_lipschitz_difference_bound
        (P n) (X n) (Y n) (hX n).aemeasurable (hY n).aemeasurable
        (fun _ => Real.sqrt (normalizedLengthScale (n+1))) (integrable_const _)
        (fun q => (dist_comm _ _).trans_le (original_mark_full_gp_distance_le F (n+1) q)) G hBound L hLip
      simpa only [Real.norm_eq_abs,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] using h
    · simpa only [mul_zero] using hS.const_mul (L : ℝ)
  have hF := hDiff.add hTest'
  simp only [sub_add_cancel,zero_add] at hF
  exact hF.congr fun n =>
    (integral_map (hY n).aemeasurable hLip.continuous.aestronglyMeasurable).symm

end WP.V5.Brownian.BC.WPQStarClassCoupling
