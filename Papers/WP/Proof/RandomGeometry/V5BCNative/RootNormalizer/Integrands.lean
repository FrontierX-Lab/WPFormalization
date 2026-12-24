import Papers.WP.Proof.RandomGeometry.V5BCNative.RootNormalizer.RegularVariation

/-! Measurable literal integrands for the SAME native q. The root ratio is
exactly its actual finite child-Pi convolution divided by actual f_n. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WP.V5.Brownian.BC.RootNormalizer
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot StarFactor ChildLaw RootEnvelope
open WP.V5.Brownian.BC.Convolution

def rootDegreeReal (d : RootDecoration) : ℝ := blackPorts d.1

def rootPower (d : RootDecoration) : ℝ := (blackPorts d.1:ℝ)^((5:ℝ)/2)

def rootRatio (n : ℕ) (d : RootDecoration) : ℝ :=
  (convolutionMass (blackPorts d.1) (n-redBit d.1)).toReal / (ordinaryLeafMass n).toReal

theorem measurable_rootDegreeReal : Measurable rootDegreeReal := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  change Measurable (fun _ : Coordinates p.shape × PatchRootMark p => (blackPorts p:ℝ))
  exact measurable_const

theorem measurable_rootPower : Measurable rootPower := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  change Measurable (fun _ : Coordinates p.shape × PatchRootMark p => (blackPorts p:ℝ)^((5:ℝ)/2))
  exact measurable_const

theorem measurable_rootRatio (n : ℕ) : Measurable (rootRatio n) := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  change Measurable (fun _ : Coordinates p.shape × PatchRootMark p =>
    (convolutionMass (blackPorts p) (n-redBit p)).toReal / (ordinaryLeafMass n).toReal)
  exact measurable_const

theorem rootPower_nonneg (d : RootDecoration) : 0 ≤ rootPower d :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem rootRatio_nonneg (n : ℕ) (d : RootDecoration) : 0 ≤ rootRatio n d :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem integrable_rootPower (hm : rootFiveHalvesMoment ≠ ∞) : Integrable rootPower rootDecorationQ := by
  apply (lintegral_ofReal_ne_top_iff_integrable measurable_rootPower.aestronglyMeasurable
    (Eventually.of_forall rootPower_nonneg)).mp
  exact hm

theorem integral_rootDegreeReal :
    (∫ d, rootDegreeReal d ∂rootDecorationQ) = expectedChildren.toReal := by
  have he : rootDegreeReal = fun d : RootDecoration => (blackPorts d.1:ℝ≥0∞).toReal := by
    funext d
    simp [rootDegreeReal]
  rw [he,integral_toReal measurable_rootDecorationK.aemeasurable
    (Eventually.of_forall (fun d : RootDecoration => by simp))]
  rfl

theorem integral_rootRatio_eq [IsProbabilityMeasure ordinaryChildLaw] (n : ℕ) (hn : 2≤n) :
    (∫ d, rootRatio n d ∂rootDecorationQ) = (rootNormalizer n).toReal / (ordinaryLeafMass n).toReal := by
  unfold rootRatio
  rw [integral_div]
  congr 1
  rw [integral_toReal (measurable_rootConvolutionMass n).aemeasurable
    (Eventually.of_forall (fun d : RootDecoration =>
      lt_top_iff_ne_top.mpr (convolutionMass_ne_top (blackPorts d.1) (n-redBit d.1)))),
    ← rootNormalizer_eq_convolution_integral n hn]

theorem rootRatio_pointwise [IsProbabilityMeasure ordinaryChildLaw]
    (c : ℝ) (hc : 0<c)
    (hReg : Tendsto (fun n : ℕ => (ordinaryLeafMass n).toReal / (n:ℝ)^(-((3:ℝ)/2))) atTop (𝓝 c))
    (d : RootDecoration) :
    Tendsto (fun n : ℕ => rootRatio n d) atTop (𝓝 (rootDegreeReal d)) :=
  actual_convolution_shift_ratio (blackPorts d.1) (redBit d.1) c hc hReg

end WP.V5.Brownian.BC.RootNormalizer
