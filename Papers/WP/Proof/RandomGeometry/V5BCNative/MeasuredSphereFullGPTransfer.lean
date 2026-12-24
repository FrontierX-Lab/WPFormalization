import Papers.WP.Proof.Geometry.CompleteFinitePointedGP
import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereActualRootedGP
import Papers.WP.Proof.Geometry.CompactProperEndpoint.MetricTopology
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The unprojected global pointed GP errors in the finite (Y.13)
comparison, using the same complete raw and compact trimmed surfaces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory WP.V5.MeasuredGeometry
open scoped Topology ENNReal MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps

/-- The actual unprojected finite sphere differs from any compact
comparison sphere in original global pointed GP by at most its
original compact GHP error plus the literal projection error. -/
theorem original_sphere_full_gp_le_trimmed_ghp
    (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [Fintype (ParabolicCuspClass Γ)] (o : OrbitSurface Γ)
    (hArea : OrbitSurface.area Γ univ ≠ ⊤) (s : ℝ) (hs : 0 < s) (Z : CompactPointedMeasured) :
    compactGP (originalSphereScaledFullPointedMeasured Γ o s hs) Z.toPointedMeasured ≤
      Real.sqrt s + compactGHPDistance (toCompactGHP (originalSphereScaledTrimPointedMeasured Γ o hArea s hs))
        (toCompactGHP Z) := by
  let X := originalSphereScaledFullPointedMeasured Γ o s hs
  let Y := originalSphereScaledTrimPointedMeasured Γ o hArea s hs
  let _ : ProperSpace X := by
    change @ProperSpace (OrbitSurface Γ) (positiveScaledMetric s hs).toPseudoMetricSpace
    exact positiveScaledMetric_proper s hs
  let _ : IsFiniteMeasure X.measure := by
    constructor
    change ((OrbitSurface.area Γ univ)⁻¹ • OrbitSurface.area Γ) univ < ⊤
    rw [Measure.smul_apply,smul_eq_mul]
    have hPos := WP.Geometry.HyperbolicModel.CompleteFiniteType.actual_area_positive Γ
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hPos.ne'))
      (lt_top_iff_ne_top.mpr hArea)
  let _ : CompactSpace Y := Y.compact
  let _ : CompactSpace Z := Z.compact
  have hT := complete_finite_pointed_gp_triangle X Y.toPointedMeasured Z.toPointedMeasured
  have hClip := original_sphere_full_area_rooted_gp_le_sqrt_scale Γ o hArea s hs
  have hCompact := CompactMeasuredComparison.compactGP_le_compactGHP Y Z
  have hRep : compactGHPDistance (toCompactGHP Y) (toCompactGHP Z) =
      compactGHP Y.toPointedMeasured Z.toPointedMeasured := CompactGHPQuotient.representative_inf_eq Y Z
  rw [hRep]
  exact hT.trans (add_le_add hClip hCompact)

/-- On the same finite sampled surface and comparison code, the actual
global unprojected GP error tends to zero if the paired trimmed compact
GHP error does. This retains the full area and the same raw root. -/
theorem original_finite_sphere_full_gp_error_of_trimmed_coupling_along_sizes
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (size : ℕ → ℕ) (hSize : Tendsto size atTop atTop) (P : ∀ n, Measure (Ω n))
    (Γ : ∀ n, Ω n → Subgroup SL(2,ℝ)) [∀ n w, DiscreteTopology (Γ n w)]
    [∀ n w, IsCancelSMul (Γ n w) ℍ] [∀ n w, Fintype (ParabolicCuspClass (Γ n w))]
    (hArea : ∀ n w, OrbitSurface.area (Γ n w) univ ≠ ⊤)
    (o : ∀ n w, OrbitSurface (Γ n w)) (Z : ∀ n, Ω n → CompactPointedMeasured) :
    let s (n : ℕ) := ((size n+1:ℕ):ℝ)^(-(1/4:ℝ))
    let hs (n : ℕ) : 0 < s n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) _
    let X n w := originalSphereScaledFullPointedMeasured (Γ n w) (o n w) (s n) (hs n)
    let Y n w := originalSphereScaledTrimPointedMeasured (Γ n w) (o n w) (hArea n w) (s n) (hs n)
    (∀ ε > 0, Tendsto (fun n => P n {w | ε < compactGHPDistance
      (toCompactGHP (Y n w)) (toCompactGHP (Z n w))}) atTop (𝓝 0)) →
    ∀ ε > 0, Tendsto (fun n => P n {w | ε < compactGP (X n w) (Z n w).toPointedMeasured}) atTop (𝓝 0) := by
  intro s hs X Y hDist ε hε
  let L (n : ℕ) := ((size n+1:ℕ):ℝ)^(1/4:ℝ)
  have hL : Tendsto L atTop atTop := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).comp
    (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hSize))
  have hTendsto : Tendsto s atTop (𝓝 0) := (tendsto_inv_atTop_zero.comp hL).congr
    (fun n => (Real.rpow_neg (Nat.cast_nonneg _) _).symm)
  have hSqrt : Tendsto (fun n => Real.sqrt (s n)) atTop (𝓝 0) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hTendsto
    change Tendsto (fun n => Real.sqrt (s n)) atTop (𝓝 (Real.sqrt 0)) at h
    rwa [Real.sqrt_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hDist (ε / 2) (half_pos hε))
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hSqrt.eventually (gt_mem_nhds (half_pos hε))] with n hn
  apply measure_mono
  intro w hw
  have hGP := original_sphere_full_gp_le_trimmed_ghp (Γ n w) (o n w) (hArea n w) (s n) (hs n) (Z n w)
  change ε < compactGP (X n w) (Z n w).toPointedMeasured at hw
  change ε / 2 < compactGHPDistance (toCompactGHP (Y n w)) (toCompactGHP (Z n w))
  change compactGP (X n w) (Z n w).toPointedMeasured ≤ Real.sqrt (s n) +
    compactGHPDistance (toCompactGHP (Y n w)) (toCompactGHP (Z n w)) at hGP
  linarith only [hn,hw,hGP]

/-- The original consecutive-size form of the untrimmed GP transfer. -/
theorem original_finite_sphere_full_gp_error_of_trimmed_coupling
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (Γ : ∀ n, Ω n → Subgroup SL(2,ℝ)) [∀ n w, DiscreteTopology (Γ n w)]
    [∀ n w, IsCancelSMul (Γ n w) ℍ] [∀ n w, Fintype (ParabolicCuspClass (Γ n w))]
    (hArea : ∀ n w, OrbitSurface.area (Γ n w) univ ≠ ⊤)
    (o : ∀ n w, OrbitSurface (Γ n w)) (Z : ∀ n, Ω n → CompactPointedMeasured) :
    let s (n : ℕ) := ((n+1:ℕ):ℝ)^(-(1/4:ℝ))
    let hs (n : ℕ) : 0 < s n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) _
    let X n w := originalSphereScaledFullPointedMeasured (Γ n w) (o n w) (s n) (hs n)
    let Y n w := originalSphereScaledTrimPointedMeasured (Γ n w) (o n w) (hArea n w) (s n) (hs n)
    (∀ ε > 0, Tendsto (fun n => P n {w | ε < compactGHPDistance
      (toCompactGHP (Y n w)) (toCompactGHP (Z n w))}) atTop (𝓝 0)) →
    ∀ ε > 0, Tendsto (fun n => P n {w | ε < compactGP (X n w) (Z n w).toPointedMeasured}) atTop (𝓝 0) := by
  exact original_finite_sphere_full_gp_error_of_trimmed_coupling_along_sizes id tendsto_id
    P Γ hArea o Z

end WP.V5.Brownian
