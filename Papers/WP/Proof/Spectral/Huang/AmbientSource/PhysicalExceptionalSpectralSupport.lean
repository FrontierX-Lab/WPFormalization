import Papers.WP.Proof.Spectral.Huang.AmbientSource.NativeExceptionalSpectralSupport
import Papers.WP.Proof.Spectral.Huang.AmbientSource.SpectralProjectionTransport
import Papers.WP.Proof.Spectral.ActualLaplacian.GlobalEnergy.ZeroEigenspace
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualTraceTargets.DetectorPhysicalModes

/-! Transport the finite exceptional calculus to the same actual physical
L² space. Removing the constant leaves the original positive eigenspaces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Spectral WP.V5.Spectral.DetectorProof WP.V5.Spectral.ActualMeanCorrection
open WP.V5.Spectral.HuangContinuous WP.V5.Spectral.CriticalMeanProof
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Task2.CriticalMoving.PartialSpectral WP.V5.AmbientMultiplicity
open WP.V5.Spectral.FullMultiplicity (ExactIndex)
open WP.V5.Spectral.ActualMovingTests
open Set MeasureTheory ContinuousLinearMap
open scoped UpperHalfPlane MatrixGroups CStarAlgebra InnerProductSpace

namespace WP.V5.AmbientSpectral

universe u v w
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H)
  {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)
  (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0)) (hn : 1 ≤ n)

local notation "Surface" => BorderedGeometry.surface (AmbientRealization.model A g n X)
local notation "E" => Lp ℂ 2 (QuotientSurface.area Surface)
local notation "Γ" => SL2Lift.group (sourceLift W g n hs X)
local notation "U" => sourceNativeL2Equiv Surface (hc g n X) (sourceLift W g n hs X)
local notation "R" => actualHuangNativeShiftedInverse A B W g n hs X hn
local notation "hGraph" => ActualOperator.closedDifferentialGraph_singleValued Γ
local notation "constMode" => sourceNormalizedConstant A g n X

include hn in
private theorem actual_source_noncompact : ¬ IsCompact (univ : Set (ActualPDE.Surface Γ)) := by
  let C := (W.typeData g n hs).sourceCusps X
  have hCount : C.atlas.count = n := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr C.labels).symm
  exact Cusps.actual_noncompact_of_positive_cusp_atlas Γ C.atlas (by rwa [hCount])

def actualExceptionalProjection (ell : ℝ) : E →L[ℂ] E :=
  (U).conjStarAlgEquiv (boundedRealEigenspace R ((1 + ell)⁻¹)).starProjection

private theorem actual_exceptionalEigenspace_eq (ell : ℝ) (hell : 0 ≤ ell) :
    boundedRealEigenspace R ((1 + ell)⁻¹) = eigenspace (ActualOperator.laplacian Γ hGraph) ell := by
  ext f
  rw [mem_boundedRealEigenspace]
  exact actualHuangNativeShiftedInverse_eigenspace_iff A B W g n hs X hn ell hell f

private theorem actual_nativeL2_map_eigenspace_zero :
    (boundedRealEigenspace R ((1 + (0 : ℝ))⁻¹)).map (U).toLinearEquiv.toLinearMap =
      Submodule.span ℂ ({constMode} : Set E) := by
  rw [actual_exceptionalEigenspace_eq A B W g n hs X hn 0 le_rfl,
    ActualOperator.zero_eigenspace_eq_constants_from_graph_energy Γ hGraph,
    ActualOperator.constants,
    Submodule.map_span, Set.image_singleton]
  let k : ℂ := ((Real.sqrt (DetectorProof.surfaceArea g n))⁻¹ : ℝ)
  have hc' : U (k • ActualOperator.oneL2 Γ) = constMode :=
    sourceNormalizedConstant_eq_native_constant A B W g n hs X
  have hk : k ≠ 0 := by
    intro he
    rw [he, zero_smul, map_zero] at hc'
    simpa only [← hc', norm_zero, zero_ne_one] using sourceNormalizedConstant_norm A B g n X hs
  rw [← hc', map_smul]
  exact (Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hk) _).symm

/-- The zero Laplace energy contributes the original normalized constant projection. -/
theorem actualExceptionalProjection_zero :
    actualExceptionalProjection A B W g n hs X hn 0 =
      InnerProductSpace.rankOne ℂ constMode constMode := by
  let V := Submodule.span ℂ ({constMode} : Set E)
  rw [actualExceptionalProjection, starProjection_conj_eq U _ V
    (actual_nativeL2_map_eigenspace_zero A B W g n hs X hn)]
  ext x : 1
  exact Submodule.starProjection_unit_singleton ℂ (sourceNormalizedConstant_norm A B g n X hs) x

variable (S : SpectralGeometry H) (RH : AmbientSpectralRealization A S)

/-- At each positive exceptional energy, the actual projection uses exactly
the finite listed eigenbasis, including residual modes. -/
theorem actualExceptionalProjection_rankOne (ell : ℝ) (hp : 0 < ell) (hq : ell < 1 / 4) :
    let _ : Finite (ExactIndex S X ell) := exactIndex_finite A S RH X ell hq
    let _ := Fintype.ofFinite (ExactIndex S X ell)
    actualExceptionalProjection A B W g n hs X hn ell =
      ∑ j : ExactIndex S X ell, InnerProductSpace.rankOne ℂ
        (exactVector A S RH X ell j) (exactVector A S RH X ell j) := by
  intro hF hFt
  let V := Submodule.span ℂ (range (exactVector A S RH X ell))
  let _ : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (finite_range _)
  have hV : (boundedRealEigenspace R ((1 + ell)⁻¹)).map (U).toLinearEquiv.toLinearMap = V := by
    rw [actual_exceptionalEigenspace_eq A B W g n hs X hn ell hp.le]
    change (eigenspace (ActualOperator.laplacian Γ hGraph) ell).map
      (U).toLinearIsometry.toLinearMap = V
    rw [sourceNativeL2Equiv_eq_sourceL2Map Surface (hc g n X) (B.regularity g n hs X)
      (sourceLift W g n hs X) (B.geometry g n hs X) (B.areaCompatibility g n hs X)]
    exact actual_eigenspace_map_eq_exact_span A S RH B W
      (fun _ _ _ _ => ActualOperator.closedDifferentialGraph_singleValued _) g n hs X ell hp hq
  rw [actualExceptionalProjection, starProjection_conj_eq U _ V hV]
  exact starProjection_span_orthonormal _ (exactVector_orthonormal A S RH X ell)

include S RH in
private theorem actualExceptionalProjection_zero_comp (ell : ℝ) (hp : 0 < ell)
    (hq : ell < 1 / 4) : actualExceptionalProjection A B W g n hs X hn ell constMode = 0 := by
  let _ : Finite (ExactIndex S X ell) := exactIndex_finite A S RH X ell hq
  let _ := Fintype.ofFinite (ExactIndex S X ell)
  rw [actualExceptionalProjection_rankOne A B W g n hs X hn S RH ell hp hq, sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  have hInner : inner ℂ (exactVector A S RH X ell j) constMode = 0 := by
    rw [inner_eq_zero_symm, L2.inner_def]
    have hC : (constMode : (Surface).Point → ℂ) =ᵐ[(Surface).area]
        fun _ => (((Real.sqrt (DetectorProof.surfaceArea g n))⁻¹ : ℝ) : ℂ) := by
      simpa only [sourceNormalizedConstant, indicator_univ] using
        (indicatorConstLp_coeFn (s := univ) (p := 2) (hμs := (Surface).finite_area)
          (hs := MeasurableSet.univ)
          (c := (((Real.sqrt (DetectorProof.surfaceArea g n))⁻¹ : ℝ) : ℂ)))
    trans ∫ x, star ((((Real.sqrt (DetectorProof.surfaceArea g n))⁻¹ : ℝ) : ℂ)) *
      RH.eigenfunction g n X j.val x ∂(Surface).area
    · apply integral_congr_ae
      filter_upwards [hC, exactVector_coe A S RH X ell j] with x hx hy
      rw [hx, hy]
      simp only [RCLike.inner_apply, starRingEnd_apply, mul_comm]
    · rw [integral_const_mul, RH.constant_orthogonal g n X j.val ell j.property, mul_zero]
  rw [InnerProductSpace.rankOne_apply, hInner, zero_smul]

include S RH in
/-- The exceptional smooth multiplier after removing the original rank-one
constant is the weighted sum of the actual positive exceptional projections. -/
theorem actual_huang_smooth_removed_operator (b : HuangBump) (ξ : ℝ → ℝ) (hξ : ExceptionalTest ξ) :
    let M := actualHuangBumpOperator A B W g n hs X hn b
    let Z : E →L[ℂ] E := 1 - InnerProductSpace.rankOne ℂ constMode constMode
    (cfc (p := IsSelfAdjoint) (fun x : ℝ => x * ξ x) M).comp Z =
      ∑ ell ∈ (actualExceptionalEnergySet Γ hGraph).erase 0,
        ((exceptionalMultiplier b ell * ξ (exceptionalMultiplier b ell) : ℝ) : ℂ) •
          actualExceptionalProjection A B W g n hs X hn ell := by
  intro M Z
  let F := resolventValue (traceMovingMultiplier b)
  let ψ : ℝ → ℝ := fun x => x * ξ x
  let φ := (U).conjStarAlgEquiv.toStarAlgHom
  let s := actualExceptionalEnergySet Γ hGraph
  let N := nativeShiftedInverse Γ hGraph (actual_source_noncompact A B W g n hs X hn)
  have hR : R = N := rfl
  have hN : IsSelfAdjoint R := (actualHuangNativeShiftedInverse_data A B W g n hs X hn).1
  have hF : Continuous F := resolventValue_continuous _
  have hψ : Continuous ψ := continuous_id.mul hξ.1.continuous
  have hM : M = φ (cfc (p := IsSelfAdjoint) F R) :=
    actualHuangContinuousOperator_native_cfc A B W g n hs X hn (traceMovingMultiplier b)
  have hSelf : IsSelfAdjoint M := (actualHuangBumpOperator_positive A B W g n hs X hn b).1
  have hCalc : cfc (p := IsSelfAdjoint) ψ M = φ (cfc (p := IsSelfAdjoint) (ψ ∘ F) R) := by
    rw [cfc_comp ψ F R hN hψ.continuousOn hF.continuousOn]
    symm
    exact hM ▸ φ.map_cfc ψ _ hψ.continuousOn
      (StarAlgEquiv.isometry (U).conjStarAlgEquiv).continuous (cfc_predicate F R) hSelf
  have hNative := native_huang_exceptional_cfc_eq_spectral_sum Γ hGraph
    (actual_source_noncompact A B W g n hs X hn) (traceMovingMultiplier b) ξ hξ
  change cfc (p := IsSelfAdjoint) (ψ ∘ F) N = _ at hNative
  have hWeighted (ell : ℝ) (he : ell ∈ s.erase 0) :
      0 < ell ∧ ell < 1 / 4 := by
    have h := (mem_actualExceptionalEnergySet Γ hGraph ell).mp (Finset.mem_of_mem_erase he)
    rcases h with ht | ht
    · exact ((Finset.mem_erase.mp he).1 ht).elim
    · exact ⟨ht.1, ht.2.1⟩
  let fWeight (ell : ℝ) := laplaceValue (traceMovingMultiplier b) ell
  have hSplit : cfc (p := IsSelfAdjoint) ψ M =
      ∑ ell ∈ s, ((fWeight ell * ξ (fWeight ell) : ℝ) : ℂ) •
        actualExceptionalProjection A B W g n hs X hn ell := by
    rw [hCalc, hR, hNative, map_sum]
    refine Finset.sum_congr rfl (fun ell _ => ?_)
    rw [map_smul]
    simp only [actualExceptionalProjection, hR]
    rfl
  have hZero : (0 : ℝ) ∈ s := (mem_actualExceptionalEnergySet Γ hGraph 0).mpr (Or.inl rfl)
  have hNorm : ‖constMode‖ = 1 := sourceNormalizedConstant_norm A B g n X hs
  have hConst : (InnerProductSpace.rankOne ℂ constMode constMode).comp Z = 0 := by
    ext x : 1
    change inner ℂ constMode (x - inner ℂ constMode x • constMode) • constMode = 0
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hNorm]
    simp
  have hNonzero (ell : ℝ) (he : ell ∈ s.erase 0) :
      (actualExceptionalProjection A B W g n hs X hn ell).comp Z =
        actualExceptionalProjection A B W g n hs X hn ell := by
    ext x : 1
    change actualExceptionalProjection A B W g n hs X hn ell
      (x - inner ℂ constMode x • constMode) = _
    rw [map_sub, map_smul, actualExceptionalProjection_zero_comp A B W g n hs X hn S RH ell
      (hWeighted ell he).1 (hWeighted ell he).2, smul_zero, sub_zero]
  change (cfc (p := IsSelfAdjoint) ψ M).comp Z = _
  rw [hSplit, ← Finset.sum_erase_add _ _ hZero, add_comp, smul_comp,
    actualExceptionalProjection_zero A B W g n hs X hn, hConst, smul_zero, add_zero]
  ext x : 1
  simp only [comp_apply, sum_apply]
  refine Finset.sum_congr rfl (fun ell he => ?_)
  have hApply := congrArg (fun T : E →L[ℂ] E => T x) (hNonzero ell he)
  change actualExceptionalProjection A B W g n hs X hn ell (Z x) = _ at hApply
  simp only [smul_apply, hApply]
  have hScalar : fWeight ell = exceptionalMultiplier b ell := by
    dsimp only [fWeight]
    rw [laplaceValue, laplaceParameter_of_le ell (hWeighted ell he).2.le, coordinate_fourier,
      Complex.ofReal_re, trace_moving_multiplier_coordinate]
  rw [hScalar]

end WP.V5.AmbientSpectral
