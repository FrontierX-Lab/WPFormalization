import Papers.WP.Proof.Spectral.Cusps.ActualShortPantsPositiveWP
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningDenseOrderedLimit
import Papers.WP.Proof.Spectral.CriticalMatching.ActualTruncatedCount

/-! Identification of the actual inclusive count with the literal
j-th positive eigenvalue, preserving multiplicity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true

universe u v w z

open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal Topology

namespace WP.V5.Spectral.ShortPantsResidual

open WP.External WP.External.HyperbolicPacking WP.External.ShortActualCutRealizationGeometry
open WP.External.ShortFillingGeometry WP.Geometry.HyperbolicModel WP.Probability
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Joint PartialSpectral
open WP.V5.Task2.ShortCurves WP.V5.Stage1.CriticalMatching WP.Spectral
open WP.V5.Spectral.FunnelSmallSpectrumProof

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}

private def nonnegativeEnergy (e : ActualOperator.LowEnergy) : ℝ≥0 := ⟨e.val, e.property.1⟩

private theorem measurable_nonnegativeEnergy : Measurable nonnegativeEnergy :=
  measurable_subtype_coe.subtype_mk

set_option maxHeartbeats 5400000 in
-- The certificate compares the actual spectral measure to the full finite multiplicity sum.
/-- Counting certificate for the physical unscaled spectrum. The genuine
finite point families contribute exactly their eigenspace dimensions. -/
private theorem actual_unscaled_positive_counting
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ)) :
    CountingCertificate ℝ≥0 ((ActualOperator.lowEnergyMeasure Γ hG).map nonnegativeEnergy) := by
  classical
  let μ := ActualOperator.lowEnergyMeasure Γ hG
  have huniv : {e : ActualOperator.LowEnergy | e.val ≤ (1/4 : ℝ)} = univ :=
    eq_univ_of_forall fun e => e.property.2.le
  let : IsFiniteMeasure μ := ⟨by
    rw [← huniv]
    exact actualLowMeasure_window_lt_top Γ hG (1/4)⟩
  let ν := μ.map nonnegativeEnergy
  let : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ nonnegativeEnergy
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro B hB _
  let hf := actualWindowEnergies_finite Γ hG (1/4)
  let A := ActualOperator.laplacian Γ hG
  let d (e : ActualOperator.LowEnergy) := Module.finrank ℂ (eigenspace A e.val)
  let : ∀ e : ActualOperator.LowEnergy, FiniteDimensional ℂ (eigenspace A e.val) :=
    fun e => ActualOperator.finite_area_eigenspaces Γ hG e.val
  refine ⟨∑ e ∈ hf.toFinset, if nonnegativeEnergy e ∈ B then d e else 0, ?_⟩
  rw [Measure.map_apply measurable_nonnegativeEnergy hB, ActualOperator.lowEnergyMeasure,
    Measure.sum_apply _ (measurable_nonnegativeEnergy hB), Nat.cast_sum]
  refine (tsum_eq_sum (s := hf.toFinset) fun e he => ?_).trans ?_
  · by_cases hp : 0 < e.val
    · have hnone : ¬ IsEigenvalue A e.val := fun heig =>
        he (hf.mem_toFinset.mpr ⟨hp, e.property.2.le, heig⟩)
      rw [ite_eq_left hp, multiplicity_eq_zero_of_not_eigenvalue _ _ hnone, zero_smul]
      rfl
    · rw [ite_eq_right hp]
      rfl
  · apply Finset.sum_congr rfl
    intro e he
    have hp := (hf.mem_toFinset.mp he).1
    rw [ite_eq_left hp, Measure.smul_apply, PartialSpectral.multiplicity,
      extendedDimension_eq_finrank, Measure.dirac_apply' _ (measurable_nonnegativeEnergy hB)]
    by_cases h : nonnegativeEnergy e ∈ B <;> simp [h, d, A]

section Observable
variable {hc : CompleteAmbient A} {B : SourceBundle A hc} (W : ClassicalWPSource B)
  (hG : SourceGraphCertificates W)

private def sourceUnscaledPositivePoint {g n : ℕ} (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) : PointMeasure ℝ≥0 :=
  packageMeasure _ _ (actual_unscaled_positive_counting (sourceLift W g n hs X).group (hG g n hs X))

/-- The same first qualifying prefix, defined from the actual measure itself. -/
private def measureOrderedPoint (μ : Measure ℝ≥0) (k : ℕ) : ℝ≥0∞ :=
  sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t | (k : ℝ≥0∞) < μ (Iic t)})

private theorem measureOrderedPoint_eq_orderedPoint (ξ : PointMeasure ℝ≥0) (k : ℕ) :
    measureOrderedPoint ξ.toMeasure k = orderedPoint ξ k := by
  have hSet : {t : ℝ≥0 | (k : ℝ≥0∞) < ξ.toMeasure (Iic t)} =
      {t : ℝ≥0 | k < ξ.count ℝ≥0 (nnrealPrefixWindow t)} := by
    ext t
    change (k : ℝ≥0∞) < ξ.toMeasure (Iic t) ↔ k < ξ.count ℝ≥0 (nnrealPrefixWindow t)
    have hCount := ξ.count_spec ℝ≥0 (nnrealPrefixWindow t)
    change ξ.toMeasure (Iic t) = _ at hCount
    rw [hCount, Nat.cast_lt]
  unfold measureOrderedPoint orderedPoint
  rw [hSet]

/-- The j-th original positive subquarter eigenvalue, indexing from one.
Ranks are taken on the unscaled point measure of the actual operator. -/
def sourcePositiveEigenvalueAtRank (g n j : ℕ) (X : G.Moduli g n (fun _ => 0)) : Option ℝ :=
  if hs : WP.Stable g n then
    let μ := (ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group
      (hG g n hs X)).map nonnegativeEnergy
    let r := measureOrderedPoint μ (j-1)
    if r = ⊤ then none else some r.toReal
  else none

set_option maxHeartbeats 5400000 in
-- The rank comparison transports actual prefix mass through the spectral counting certificate.
/-- The original rank event equals the inclusive full-multiplicity
count with the same physical cutoff. -/
theorem sourcePositiveEigenvalueAtRank_le_iff
    (g n j : ℕ) (X : G.Moduli g n (fun _ => 0)) (hs : WP.Stable g n)
    (hj : 1 ≤ j) (t : ℝ) (ht : 0 ≤ t) :
    (∃ ell : ℝ, sourcePositiveEigenvalueAtRank W hG g n j X = some ell ∧ ell ≤ t) ↔
      (j : ℝ) ≤ (sourcePositiveLowMeasure W hG g n X {x | x.val ≤ t}).toReal := by
  let ξ := sourceUnscaledPositivePoint W hG hs X
  let r := orderedPoint ξ (j-1)
  let M := Real.toNNReal t
  have hM : (M : ℝ) = t := Real.coe_toNNReal _ ht
  have hPrefix : ξ.toMeasure (Iic M) = sourcePositiveLowMeasure W hG g n X {x | x.val ≤ t} := by
    rw [sourcePositiveLowMeasure, dite_eq_left hs]
    change ((ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group
      (hG g n hs X)).map nonnegativeEnergy) (Iic M) = _
    rw [Measure.map_apply measurable_nonnegativeEnergy measurableSet_Iic]
    congr 1
    ext e
    change e.val ≤ (M : ℝ) ↔ e.val ≤ t
    rw [hM]
  rw [← hPrefix]
  have hCount := ξ.count_spec ℝ≥0 (nnrealPrefixWindow M)
  change ξ.toMeasure (Iic M) = _ at hCount
  rw [hCount, ENNReal.toReal_natCast]
  have hRank := orderedPoint_le_iff ξ (j-1) M
  have hNat : j - 1 < ξ.count ℝ≥0 (nnrealPrefixWindow M) ↔
      (j : ℝ) ≤ (ξ.count ℝ≥0 (nnrealPrefixWindow M) : ℝ) := by
    rw [Nat.cast_le]
    omega
  rw [← hNat, ← hRank, sourcePositiveEigenvalueAtRank, dite_eq_left hs]
  change (∃ ell, (if measureOrderedPoint ξ.toMeasure (j-1) = ⊤ then none
    else some (measureOrderedPoint ξ.toMeasure (j-1)).toReal) = some ell ∧ ell ≤ t) ↔
      r ≤ (M : ℝ≥0∞)
  rw [measureOrderedPoint_eq_orderedPoint]
  change (∃ ell, (if r = ⊤ then none else some r.toReal) = some ell ∧ ell ≤ t) ↔ r ≤ (M : ℝ≥0∞)
  constructor
  · rintro ⟨ell, hell, hle⟩
    by_cases hr : r = ⊤
    · simp [hr] at hell
    · rw [ite_eq_right hr, Option.some.injEq] at hell
      rw [← ENNReal.ofReal_toReal hr, ← ENNReal.ofReal_coe_nnreal, hM]
      exact ENNReal.ofReal_le_ofReal (hell.symm ▸ hle)
  · intro hr
    have htop := ne_top_of_le_ne_top ENNReal.coe_ne_top hr
    refine ⟨r.toReal, ite_eq_right htop, ?_⟩
    have hr' := ENNReal.toReal_mono ENNReal.coe_ne_top hr
    rwa [ENNReal.coe_toReal, hM] at hr'

end Observable

variable (T : MulticurveTopology.{u, v, w, z} G H)
  (RG : MulticurveRestrictionGeometry G H T) (C : CollarGeometry G H T)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {B : SourceBundle A AC.complete_domain} (W : ClassicalWPSource B)
  (hG : SourceGraphCertificates W)

set_option maxHeartbeats 5400000 in
-- The limit proof identifies the evolving probability events pointwise on each geometric source.
include RG C Cuts in
/-- The shrinking bound in Corollary 14.4 with literal existence of the
same j-th actual positive eigenvalue. -/
theorem wp_many_small_positive_shrinking_eigenvalues
    (MI : MirzakhaniIntegration G H T)
    (n j : ℕ → ℕ) (hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop)
    (hj : Tendsto j atTop atTop)
    (hSmall : Tendsto (fun g => (j g : ℝ) / WP.pantsScale g (n g)) atTop (𝓝 0)) :
    Tendsto (fun g => (wpProbability G g (n g)).real
      {X | ∃ ell, sourcePositiveEigenvalueAtRank W hG g (n g) (j g) X = some ell ∧
        ell ≤ 12 * Real.sqrt ((j g : ℝ) / WP.pantsScale g (n g))}) atTop (𝓝 1) := by
  apply (wp_many_small_positive_shrinking_rank T RG C AC Cuts W hG MI n j hn hj hSmall).congr'
  filter_upwards [eventually_ge_atTop (2:ℕ),fast_cusps_eventually_two n hn,hj.eventually_ge_atTop 1]
    with g hg hn' hj'
  have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
  congr 1
  ext X
  exact (sourcePositiveEigenvalueAtRank_le_iff W hG g (n g) (j g) X hs hj'
    _ (by positivity)).symm

end WP.V5.Spectral.ShortPantsResidual
