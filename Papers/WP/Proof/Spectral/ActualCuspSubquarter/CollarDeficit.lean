import Math.Analysis.ODE.UnitCuspTailDeficit
import Papers.WP.Proof.Spectral.ActualCuspSubquarter.PeriodIntegrals
import Papers.WP.Proof.Spectral.ActualCuspExclusion.Hardy
import Papers.WP.Proof.Geometry.ActualComplexHalfCollarMass.CircleMassPoincare

/-! The sharp threshold excess controls the fixed transition collar in the
actual unit cusp, with the same area and conformal-gradient density. -/

noncomputable section
set_option autoImplicit false

open Filter Function MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ContDiff ENNReal

namespace WP.Geometry.HyperbolicCusps

open HyperbolicModel HyperbolicMargulis HyperbolicModel.Axial.AxisClassification
open WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.CuspPhysicalArea WP.V5.Spectral.CuspRadialEnergy

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The actual boundary mean at the unit horocycle. -/
def actualUnitCuspMean (P : SL(2, ℝ)) (u : ActualPDE.Surface Γ → ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..1, u (actualUnitCuspHeightProjection Γ P (x,1))

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem actual_unit_cusp_periodic_horizontal (P : SL(2, ℝ)) (γ : Γ)
    (hFrame : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (y : ℝ) (hy : 0 < y) :
    actualUnitCuspHeightProjection Γ P (1,y) = actualUnitCuspHeightProjection Γ P (0,y) := by
  let a := physicalPoint 0 (0,y)
  let b := physicalPoint 0 (1,y)
  have ha := physicalPoint_height_re_im ((0 : ℝ),y) hy
  have hb := physicalPoint_height_re_im ((1 : ℝ),y) hy
  have hShift : (1 : ℝ) +ᵥ a = b := by
    apply UpperHalfPlane.ext_re_im
    · simp only [a, b, UpperHalfPlane.vadd_re, ha.1, hb.1, add_zero]
    · simp only [a, b, UpperHalfPlane.vadd_im, ha.2, hb.2]
  have h := framed_parabolic_zpow P (γ : SL(2, ℝ)) 1 hFrame (1 : ℤ) a
  simp only [zpow_one, Int.cast_one, one_mul, hShift] at h
  change OrbitSurface.projection Γ (P • b) = OrbitSurface.projection Γ (P • a)
  rw [← h]
  exact OrbitSurface.projection_smul Γ γ _

set_option maxHeartbeats 1500000 in
-- Exact Fubini, both native directional derivatives, and the sharp mean-mode bound.
/-- An actual surface function whose boundary mean vanishes pays for all its
mass and gradient on the original height-one-to-two collar out of the
nonnegative excess of its tail energy over one quarter of the tail mass. -/
theorem actualUnitCuspHeight_tail_deficit_controls_collar
    (P : SL(2, ℝ)) (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    (hFrame : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (hC1 : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (hEI : Integrable (complexSurfaceGradientDensity Γ u hC1) (OrbitSurface.area Γ))
    (h0 : actualUnitCuspMean Γ P u = 0) :
    let C := actualUnitCuspHeightRegion Γ P (Ioc (1 : ℝ) 2)
    let T := actualUnitCuspHeightRegion Γ P (Ioi (1 : ℝ))
    let e := complexSurfaceGradientDensity Γ u hC1
    let D := (∫ z in T, e z ∂OrbitSurface.area Γ) -
      (1 / 4) * ∫ z in T, ‖u z‖ ^ 2 ∂OrbitSurface.area Γ
    0 ≤ D ∧ (∫ z in C, ‖u z‖ ^ 2 ∂OrbitSurface.area Γ) ≤ 2 * D ∧
      (∫ z in C, e z ∂OrbitSurface.area Γ) ≤ 3 * D := by
  intro C T e D
  let π := actualUnitCuspHeightProjection Γ P
  let F (p : ℝ × ℝ) := u (π p)
  let dY := radialDerivative Γ u P 0
  let dX (p : ℝ × ℝ) := fderiv ℝ (frameLift Γ u P) (physicalCoordinate 0 p) 1
  let U := {p : ℝ × ℝ | 0 < p.2}
  have huFrame := frameLift_contDiffOn Γ u P hC1
  have hCoord (p : ℝ × ℝ) (hp : p ∈ U) :
      physicalCoordinate 0 p ∈ UpperHalfPlane.upperHalfPlaneSet := by
    change 0 < p.2 at hp
    simpa [physicalCoordinate] using hp
  have hCoordC : Continuous (physicalCoordinate 0) := by
    unfold physicalCoordinate
    fun_prop
  have hF (p : ℝ × ℝ) : F p = frameLift Γ u P (physicalCoordinate 0 p) :=
    (frameLift_physical Γ u P 0 p).symm
  have hFC : ContinuousOn F U :=
    (huFrame.continuousOn.comp hCoordC.continuousOn hCoord).congr (fun p _ => hF p)
  have hYC : ContinuousOn dY U := by
    simpa only [zero_add] using radialDerivative_continuousOn Γ u P 0 hC1
  have hXC : ContinuousOn dX U := by
    have hDf := huFrame.fderiv_of_isOpen (m := 0) UpperHalfPlane.isOpen_upperHalfPlaneSet (by simp)
    exact (hDf.continuousOn.comp hCoordC.continuousOn hCoord).clm_apply continuousOn_const
  have hY (x y : ℝ) (hy : 0 < y) : HasDerivAt (fun t => F (x,t)) (dY (x,y)) y :=
    actual_radial_hasDerivAt Γ u P 0 x y (by simpa using hy) hC1
  have hX (y : ℝ) (hy : 0 < y) :
      ContDiff ℝ 1 (fun x => F (x,y)) ∧ ∀ x, deriv (fun t => F (t,y)) x = dX (x,y) := by
    have he : (fun x => F (x,y)) =
        frameLift Γ u P ∘ (fun x => physicalCoordinate 0 (x,y)) :=
      funext (fun x => hF (x,y))
    have hDif : ContDiff ℝ 1 (fun x => physicalCoordinate 0 (x,y)) := by
      change ContDiff ℝ 1 (fun x : ℝ => Complex.ofRealCLM x + ((0 + y : ℝ) : ℂ) * Complex.I)
      exact Complex.ofRealCLM.contDiff.add contDiff_const
    rw [he]
    refine ⟨contDiffOn_univ.mp (huFrame.comp hDif.contDiffOn (fun x _ => hCoord (x,y) hy)), ?_⟩
    intro x
    have hd' := (huFrame.differentiableOn (by norm_num)).differentiableAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (hCoord (x,y) hy))
    have hP : HasDerivAt (fun t => physicalCoordinate 0 (t,y)) 1 x := by
      simpa [physicalCoordinate] using
        (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I)
    exact (hd'.hasFDerivAt.comp_hasDerivAt x hP).deriv
  have huC : Continuous u := by
    apply (OrbitSurface.continuous_iff Γ u).mpr
    have h := hu.1.continuousOn.comp_continuous UpperHalfPlane.continuous_coe (fun z => z.im_pos)
    refine h.congr fun z => ?_
    exact dite_eq_left z.im_pos
  have heC : Continuous e := continuous_complexSurfaceGradientDensity Γ u hC1
  have he₀ (z : ActualPDE.Surface Γ) : 0 ≤ e z := by
    obtain ⟨w, rfl⟩ := OrbitSurface.projection_surjective Γ z
    change 0 ≤ complexSurfaceGradientDensity Γ u hC1 (OrbitSurface.projection Γ w)
    rw [complexSurfaceGradientDensity_projection]
    positivity
  let m (y : ℝ) := ∫ x in (0 : ℝ)..1, ‖F (x,y)‖ ^ 2 / y ^ 2
  let r (y : ℝ) := ∫ x in (0 : ℝ)..1, ‖dY (x,y)‖ ^ 2
  let a (y : ℝ) := ∫ x in (0 : ℝ)..1, ‖dX (x,y)‖ ^ 2
  let mean (y : ℝ) := ∫ x in (0 : ℝ)..1, F (x,y)
  let dmean (y : ℝ) := ∫ x in (0 : ℝ)..1, dY (x,y)
  have hArea {s : Set ℝ} (hs : MeasurableSet s) (hSub : s ⊆ Ioi (1 : ℝ)) :
      IntegrableOn m s ∧ IntegrableOn r s ∧ IntegrableOn a s ∧
      (∫ z in actualUnitCuspHeightRegion Γ P s, ‖u z‖ ^ 2 ∂OrbitSurface.area Γ) =
        (∫ y in s, m y) ∧
      (∫ z in actualUnitCuspHeightRegion Γ P s, e z ∂OrbitSurface.area Γ) =
        (∫ y in s, r y + a y) := by
    have huI : Integrable (fun z => ‖u z‖ ^ 2) (OrbitSurface.area Γ) :=
      (memLp_two_iff_integrable_sq_norm hu.2.aestronglyMeasurable).mp hu.2
    obtain ⟨hMI, hME⟩ := actualUnitCuspHeight_integral Γ P γ hγ hFrame hs hSub
      (fun z => ‖u z‖ ^ 2) (huC.norm.pow 2).measurable huI (fun _ => sq_nonneg _)
    have hMF : (fun p : ℝ × ℝ => (1 / p.2 ^ 2) * ‖u (π p)‖ ^ 2) =
        (fun p => ‖F p‖ ^ 2 / p.2 ^ 2) := by
      funext p
      change (1 / p.2 ^ 2) * ‖F p‖ ^ 2 = ‖F p‖ ^ 2 / p.2 ^ 2
      simp only [div_eq_mul_inv, mul_one, mul_comm]
    change IntegrableOn (fun p => (1 / p.2 ^ 2) * ‖u (π p)‖ ^ 2)
      (Ico (0 : ℝ) 1 ×ˢ s) (volume.prod volume) at hMI
    change _ = ∫ p in Ico (0 : ℝ) 1 ×ˢ s, (1 / p.2 ^ 2) * ‖u (π p)‖ ^ 2
      ∂volume.prod volume at hME
    rw [hMF] at hMI hME
    obtain ⟨hMi, hMe⟩ := physical_periodIntegral_fubini hMI
    obtain ⟨hEI', hEE⟩ := actualUnitCuspHeight_integral Γ P γ hγ hFrame hs hSub e
      heC.measurable hEI he₀
    let S := Ico (0 : ℝ) 1 ×ˢ s
    let μ := (volume.prod volume).restrict S
    have hSU : S ⊆ U := by
      intro p hp
      change 0 < p.2
      exact zero_lt_one.trans (show 1 < p.2 from hSub hp.2)
    have hEs (p : ℝ × ℝ) (hp : p ∈ S) :
        (1 / p.2 ^ 2) * e (π p) = ‖dY p‖ ^ 2 + ‖dX p‖ ^ 2 := by
      have hPos : 0 < p.2 := hSU hp
      have h := physical_frame_energy Γ u P 0 p (by simpa using hPos) hC1
      change (0 + p.2) ^ 2 * (‖dX p‖ ^ 2 + ‖dY p‖ ^ 2) = e (π p) at h
      rw [← h, zero_add, ← mul_assoc, one_div_mul_cancel (pow_ne_zero 2 hPos.ne'),
        one_mul, add_comm]
    have hEsAE :
        (fun p => (1 / p.2 ^ 2) * e (π p)) =ᵐ[μ] (fun p => ‖dY p‖ ^ 2 + ‖dX p‖ ^ 2) :=
      (ae_restrict_mem (μ := volume.prod volume) (measurableSet_Ico.prod hs)).mono hEs
    have hSumI : Integrable (fun p => ‖dY p‖ ^ 2 + ‖dX p‖ ^ 2) μ := hEI'.congr hEsAE
    have hYi : Integrable (fun p => ‖dY p‖ ^ 2) μ := hSumI.mono'
      (((hYC.norm.pow 2).mono hSU).aestronglyMeasurable (measurableSet_Ico.prod hs))
      (Eventually.of_forall fun p => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact le_add_of_nonneg_right (sq_nonneg _))
    have hXi : Integrable (fun p => ‖dX p‖ ^ 2) μ := hSumI.mono'
      (((hXC.norm.pow 2).mono hSU).aestronglyMeasurable (measurableSet_Ico.prod hs))
      (Eventually.of_forall fun p => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact le_add_of_nonneg_left (sq_nonneg _))
    obtain ⟨hr, hr'⟩ := physical_periodIntegral_fubini hYi
    obtain ⟨ha, ha'⟩ := physical_periodIntegral_fubini hXi
    refine ⟨hMi, hr, ha, hME.trans hMe, ?_⟩
    rw [hEE, integral_congr_ae hEsAE, integral_add hYi hXi, hr', ha', integral_add hr ha]
  obtain ⟨hmT, hrT, haT, hMT, hET⟩ := hArea measurableSet_Ioi Subset.rfl
  obtain ⟨_, _, _, hMC, hEC⟩ := hArea measurableSet_Ioc Ioc_subset_Ioi_self
  have hMeanM (y : ℝ) (hy : y ∈ Ioi (1 : ℝ)) : ‖mean y‖ ^ 2 / y ^ 2 ≤ m y := by
    have h := norm_sq_periodIntegral_le _ (hX y (zero_lt_one.trans hy)).1.continuous
    simpa only [mean, m, intervalIntegral.integral_div] using
      div_le_div_of_nonneg_right h (sq_nonneg y)
  have hMeanR (y : ℝ) (hy : y ∈ Ioi (1 : ℝ)) : ‖dmean y‖ ^ 2 ≤ r y := by
    have hS (x : ℝ) : (x,y) ∈ U := by
      change 0 < y
      exact zero_lt_one.trans hy
    exact norm_sq_periodIntegral_le _
      (hYC.comp_continuous (continuous_id.prodMk continuous_const) hS)
  have hMeanA (y : ℝ) (hy : y ∈ Ioi (1 : ℝ)) : m y - ‖mean y‖ ^ 2 / y ^ 2 ≤ a y := by
    have hy₀ : 0 < y := zero_lt_one.trans hy
    have h := actual_circle_C1_mass_le_mean_energy _ (hX y hy₀).1
      (congrArg u (actual_unit_cusp_periodic_horizontal Γ P γ hFrame y hy₀))
    simp_rw [(hX y hy₀).2] at h
    change (∫ x in (0 : ℝ)..1, ‖F (x,y)‖ ^ 2) ≤
      ‖mean y‖ ^ 2 + ((2 * Real.pi) ^ 2)⁻¹ * a y at h
    have hA : 0 ≤ a y := intervalIntegral.integral_nonneg_of_forall zero_le_one
      (fun _ => sq_nonneg _)
    have hQ : ((2 * Real.pi) ^ 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by nlinarith [Real.pi_gt_three])
    have hB : ((2 * Real.pi) ^ 2)⁻¹ * a y ≤ a y * y ^ 2 :=
      (mul_le_of_le_one_left hA hQ).trans
        (le_mul_of_one_le_right hA (by nlinarith [show 1 < y from hy]))
    unfold m
    rw [intervalIntegral.integral_div, ← sub_div]
    exact (div_le_iff₀ (sq_pos_of_pos hy₀)).mpr (by linarith)
  have hMeanD (y : ℝ) (hy : y ∈ Ici (1 : ℝ)) : HasDerivAt mean (dmean y) y :=
    hasDerivAt_physical_periodIntegral F dY hFC hYC hY y (zero_lt_one.trans_le hy)
  have hdMean : ContinuousOn dmean (Ici (1 : ℝ)) := continuousOn_physical_periodIntegral dY hYC
  have h := WP.Analysis.unit_cusp_tail_deficit_controls_collar
    mean dmean h0 hMeanD hdMean m r a hmT hrT haT hMeanM hMeanR hMeanA
  dsimp [D, C, T]
  rw [hMT, hET, hMC, hEC]
  exact h

end WP.Geometry.HyperbolicCusps
