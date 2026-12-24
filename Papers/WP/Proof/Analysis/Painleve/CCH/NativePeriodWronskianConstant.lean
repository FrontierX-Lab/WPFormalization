import Papers.WP.Proof.Analysis.Painleve.CCH.NativeSmallPeriodImaginaryJet

/-! The two original actual periods solve the same original PF equation.
Their Wronskian is constant on the actual open upper half-disk. -/
noncomputable section
namespace WP.Analysis.PainleveNativePeriodBasis
open Complex Set Filter
open PainleveNativeLowerContour PainleveNativeSmallCircle PainleveNativeElliptic
open scoped Topology

def actualPeriodWronskian (s : ℂ) : ℂ :=
  nativeLowerContourPeriod s * deriv nativeSmallCirclePeriod s -
    deriv nativeLowerContourPeriod s * nativeSmallCirclePeriod s

lemma nativePeriodDomain_convex : Convex ℝ lowerContourDomain := by
  have hh : Convex ℝ {s : ℂ | 0 < s.im} := by
    change Convex ℝ (Complex.imLm ⁻¹' Ioi (0 : ℝ))
    exact (convex_Ioi (0 : ℝ)).linear_preimage Complex.imLm
  have hb : Convex ℝ {s : ℂ | ‖s‖ < 1 / 6} := by
    simpa only [Metric.ball, dist_zero_right] using convex_ball (0 : ℂ) (1 / 6 : ℝ)
  exact hh.inter hb

lemma nativePeriodDomain_connected : IsConnected lowerContourDomain :=
  ⟨⟨_, nativeImaginaryEnergy_mem (by norm_num : (0 : ℝ) < 1 / 12)
      (by norm_num : (1 / 12 : ℝ) < 1 / 6)⟩, nativePeriodDomain_convex.isPreconnected⟩

/-- The coefficient is 5/(12s(3s+4)) for both unchanged actual periods. -/
lemma actualPeriod_pf_equations {s : ℂ} (hs : s ∈ lowerContourDomain) :
    (deriv (deriv nativeLowerContourPeriod) s +
      (5 / (12 * s * (3 * s + 4))) * nativeLowerContourPeriod s = 0) ∧
    (deriv (deriv nativeSmallCirclePeriod) s +
      (5 / (12 * s * (3 * s + 4))) * nativeSmallCirclePeriod s = 0) :=
  ⟨nativeLowerContourPeriod_picard_fuchs_explicit hs,
    nativeSmallCirclePeriod_picard_fuchs_explicit hs.2 (lowerContour_bad_parameters hs).1⟩

theorem actualPeriodWronskian_hasDerivAt_zero {s : ℂ} (hs : s ∈ lowerContourDomain) :
    HasDerivAt actualPeriodWronskian 0 s := by
  have hJ := (nativeLowerContourPeriod_hasDerivAt hs).differentiableAt.hasDerivAt
  have hK := (nativeSmallCirclePeriod_hasDerivAt hs.2).differentiableAt.hasDerivAt
  have hJ' := nativeLowerContourPeriod_second_hasDerivAt hs
  have hK' := nativeSmallCirclePeriod_second_hasDerivAt hs.2 (lowerContour_bad_parameters hs).1
  have hh := (hJ.mul hK').sub (hJ'.mul hK)
  convert hh using 1
  · rfl
  · ring

lemma actualPeriodWronskian_differentiableOn :
    DifferentiableOn ℂ actualPeriodWronskian lowerContourDomain := fun _ hs =>
  (actualPeriodWronskian_hasDerivAt_zero hs).differentiableAt.differentiableWithinAt

theorem actualPeriodWronskian_constant {s t : ℂ}
    (hs : s ∈ lowerContourDomain) (ht : t ∈ lowerContourDomain) :
    actualPeriodWronskian s = actualPeriodWronskian t :=
  lowerContourDomain_open.is_const_of_deriv_eq_zero nativePeriodDomain_connected.isPreconnected
    actualPeriodWronskian_differentiableOn
      (fun _ hx => (actualPeriodWronskian_hasDerivAt_zero hx).deriv) hs ht

end WP.Analysis.PainleveNativePeriodBasis
