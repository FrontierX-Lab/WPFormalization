import Papers.WP.Proof.Spectral.Huang.ActualDistribution.Linearity
import Papers.WP.Proof.Spectral.Huang.ActualResolvent.Locality
import Papers.WP.Proof.Spectral.Huang.ActualPrefix.MultiplierMajorant
import Papers.WP.Proof.Spectral.Huang.Mean.ExceptionalTestQuotient
import Papers.WP.Proof.Spectral.Huang.PositiveDensityRadon.Riesz

/-! Supported Radon representation of the original positive weighted functionals. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w

namespace WP.V5.Spectral.NormalSourceMean

open WP.External WP.V5.Local.WPSource WP.V5.Local.Joint WP.V5.Local.BorderedSource
open CriticalCountProof CriticalMeanProof CriticalMeanSource ActualDistribution PositiveDensityLimit SmoothCertificate
open DetectorProof Set MeasureTheory Filter TopologicalSpace
open WP.V5.Task2.CriticalMoving
open scoped _root_.Topology

variable {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
  (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
  (Dsrc : ClassicalBorderedWPSource W A.bordered) (b : HuangBump)

include Dsrc in
def fixed_cusp_functional (E : ActualWeightedExtension G H A b)
    (n : ℕ) (hn : 1 ≤ n) : MultiplierTest →ₗ[ℝ] ℝ where
  toFun φ := E.functional n (testQuotient φ)
  map_add' φ ψ := by
    have he : testQuotient (φ+ψ : MultiplierTest) = fun x => testQuotient φ x+testQuotient ψ x := by
      funext x
      exact add_div _ _ _
    rw [he]
    exact actual_extension_add G H A B W Dsrc b E n hn _ _
      (testQuotient_exceptional φ (multiplier_test_exceptional φ)).1
      (testQuotient_exceptional ψ (multiplier_test_exceptional ψ)).1
  map_smul' c φ := by
    have he : testQuotient (c • φ : MultiplierTest) = fun x => c*testQuotient φ x := by
      funext x
      exact mul_div_assoc _ _ _
    rw [he]
    exact actual_extension_const_mul G H A B W Dsrc b E n hn c _
      (testQuotient_exceptional φ (multiplier_test_exceptional φ)).1

theorem supported_radon_of_positive_functional
    (F : MultiplierTest →ₗ[ℝ] ℝ)
    (hF : ∀ φ : MultiplierTest, (∀ x : ℝ, 0 ≤ φ x) → 0 ≤ F φ)
    (hZero : ∀ φ : MultiplierTest,
      (∀ x ∈ Icc 0 (huangMultiplierA b), testQuotient φ =ᶠ[𝓝 x] (fun _ => 0)) → F φ = 0) :
    ∃ μ : Measure AboveOne, IsLocallyFiniteMeasure μ ∧ μ.Regular ∧
      μ {x | huangMultiplierA b < x.val} = 0 ∧
      ∀ φ : MultiplierTest, Integrable (fun x : AboveOne => φ x.val) μ ∧
        F φ = ∫ x : AboveOne, φ x.val ∂μ := by
  obtain ⟨μ,hμ,hLoc,hIntegral⟩ := PositiveDensityRadon.positive_smooth_functional_has_radon F hF
  let : IsLocallyFiniteMeasure μ := hLoc
  let : μ.Regular := hμ
  have hIntegrable (φ : MultiplierTest) : Integrable (fun x : AboveOne => φ x.val) μ :=
    (PositiveDensityRadon.smoothRestriction φ).continuous.integrable_of_hasCompactSupport
      (PositiveDensityRadon.smoothRestriction φ).hasCompactSupport
  refine ⟨μ,hLoc,hμ,?_,fun φ => ⟨hIntegrable φ,(hIntegral φ).symm⟩⟩
  let U := {x : AboveOne | huangMultiplierA b < x.val}
  have hOpen : IsOpen U := isOpen_Ioi.preimage continuous_subtype_val
  change μ U = 0
  rw [hOpen.measure_eq_iSup_isCompact μ]
  apply le_antisymm _ bot_le
  simp only [iSup_le_iff]
  intro K hKU hK
  by_cases hEmpty : K.Nonempty
  · let V := Subtype.val '' K
    have hV : IsCompact (V : Set ℝ) := hK.image continuous_subtype_val
    have hVN : (V : Set ℝ).Nonempty := hEmpty.image Subtype.val
    obtain ⟨l,hl,hlMin⟩ := hV.exists_isMinOn hVN continuousOn_id
    obtain ⟨r,hr,hrMax⟩ := hV.exists_isMaxOn hVN continuousOn_id
    have hlA : huangMultiplierA b < l := by
      obtain ⟨y,hy,rfl⟩ := hl
      exact hKU hy
    let q := (huangMultiplierA b+l)/2
    have hA := bump_multiplier_gt_one b
    have hlq : q<l := by dsimp [q]; linarith
    have hqA : huangMultiplierA b < q := by dsimp [q]; linarith
    obtain ⟨χ,hχ,hχ01,hχOne,hχZero⟩ := ActualPrefix.interval_smooth_test q l r
      (hA.trans hqA) hlq (hlMin hr)
    let φ : MultiplierTest := ⟨χ,hχ.1,hχ.2.1,hχ.2.2⟩
    have hEq : F φ = 0 := by
      apply hZero
      intro x hx
      filter_upwards [Iio_mem_nhds (hx.2.trans_lt hqA)] with y hy
      change χ y/y=0
      rw [hχZero y hy.le,zero_div]
    have hχK : ∀ x ∈ K, 1 ≤ φ (x : ℝ) := by
      intro x hx
      have hxV : (x : ℝ) ∈ V := mem_image_of_mem _ hx
      exact (hχOne x ⟨hlMin hxV,hrMax hxV⟩).ge
    have hMass := (hIntegrable φ).measure_le_integral
      (Eventually.of_forall (fun x : AboveOne => (hχ01 x).1)) hχK
    rw [hIntegral φ] at hMass
    change μ K ≤ ENNReal.ofReal (F φ) at hMass
    change μ K ≤ 0
    simpa only [hEq,ENNReal.ofReal_zero] using hMass
  · have hK0 : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hEmpty
    simp [hK0]

include Dsrc in
theorem fixed_cusp_functional_zero_of_germ (E : ActualWeightedExtension G H A b)
    (n : ℕ) (hn : 1≤n) (φ : MultiplierTest)
    (h : ∀ x ∈ Icc 0 (huangMultiplierA b), testQuotient φ =ᶠ[𝓝 x] (fun _ => 0)) :
    fixed_cusp_functional G H A B W Dsrc b E n hn φ = 0 :=
  (ActualResolvent.actual_extension_eq_of_germ E n hn _ _
    (testQuotient_exceptional φ (multiplier_test_exceptional φ)).1 contDiff_const h).trans
    (ActualResponse.actual_extension_zero G H A B W Dsrc b E n hn)

theorem exceptional_weighted_test (ξ : ℝ → ℝ) (hξ : ExceptionalTest ξ) :
    ∃ φ : MultiplierTest, (φ : ℝ → ℝ) = (fun x => x*ξ x) ∧ testQuotient φ = ξ := by
  let φ : MultiplierTest := ⟨fun x => x*ξ x, contDiff_id.mul hξ.1,
    hξ.2.1.mul_left, tsupport_mul_subset_right.trans hξ.2.2⟩
  refine ⟨φ,rfl,?_⟩
  funext x
  change x*ξ x/x=ξ x
  by_cases hx : x=0
  · simp [hx,exceptionalTest_zero_below_one ξ hξ 0 zero_le_one]
  · rw [mul_comm,mul_div_cancel_right₀ _ hx]

end WP.V5.Spectral.NormalSourceMean
