import Papers.WP.Proof.Spectral.EisensteinConstantTerm.InitialWeakEquation
import Papers.WP.Proof.Spectral.ActualLaplacian.ActualChartAdjointRegularity

/-! The original Eisenstein series is a classical eigenfunction in its
half-plane of convergence, by local regularity of the actual weak equation. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Filter Set MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups Topology ContDiff

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal

local notation "H" => UpperHalfPlane.upperHalfPlaneSet

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem initial_eisenstein_zeroExtendedLift_continuousOn_of_initial (hE : InitialEisensteinIdentification Γ C E)
    (j : Fin C.count) (s : ℂ) (hs : 1 < s.re) :
    ContinuousOn (ActualPDE.zeroExtendedLift Γ (E j s)) H := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  let g (z : H) : ℍ := ⟨z.val,z.property⟩
  have hg : Continuous g := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr continuous_subtype_val
  apply ((initial_eisenstein_lift_continuous_of_initial Γ C E hE j s hs).comp hg).congr
  intro z
  change E j s (OrbitSurface.projection Γ (g z)) = ActualPDE.zeroExtendedLift Γ (E j s) z.val
  simp [ActualPDE.zeroExtendedLift,g,show 0 < z.val.im from z.property]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem initial_eisenstein_zeroExtendedLift_continuousOn (hE : EisensteinIdentification Γ C E)
    (j : Fin C.count) (s : ℂ) (hs : 1 < s.re) :
    ContinuousOn (ActualPDE.zeroExtendedLift Γ (E j s)) H :=
  initial_eisenstein_zeroExtendedLift_continuousOn_of_initial Γ C E hE.1 j s hs

private theorem local_memLp_of_continuousOn {U K : Set ℂ} {f : ℂ → ℂ}
    (hf : ContinuousOn f U) (hK : IsCompact K) (hKU : K ⊆ U) :
    MemLp f 2 (volume.restrict K) := by
  have h : ContinuousOn f K := hf.mono hKU
  have : IsFiniteMeasure ((volume : Measure ℂ).restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  obtain ⟨R,hR⟩ := (hK.image_of_continuousOn h.norm).bddAbove
  exact MemLp.of_bound (h.aestronglyMeasurable_of_isCompact hK hK.isClosed.measurableSet) R
    ((ae_restrict_mem hK.isClosed.measurableSet).mono fun z hz => hR (mem_image_of_mem (fun w => ‖f w‖) hz))

/-- Local elliptic regularity recovers the original, pointwise defined
Eisenstein lift and its classical eigenvalue equation on Re(s)>1. -/
theorem original_initial_eisenstein_smooth_eigenfunction_of_initial (hE : InitialEisensteinIdentification Γ C E)
    (j : Fin C.count) (s : ℂ) (hs : 1 < s.re) :
    ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ (E j s)) H ∧
    ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ (E j s) z =
      s*(1-s)*E j s (OrbitSurface.projection Γ z) := by
  let u := ActualPDE.zeroExtendedLift Γ (E j s)
  let eigenvalue : ℂ := s*(1-s)
  let V (z : ℂ) : ℂ := -eigenvalue * ((z.im^2 : ℝ) : ℂ)⁻¹
  have hU := UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hu := initial_eisenstein_zeroExtendedLift_continuousOn_of_initial Γ C E hE j s hs
  have hIm2 : ContDiff ℝ ∞ (fun z : ℂ => ((z.im^2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.pow 2)
  have hV : ContDiffOn ℝ ∞ V H := by
    exact contDiffOn_const.mul (hIm2.contDiffOn.inv (fun z hz =>
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (show 0 < z.im from hz).ne')))
  have hTest (φ : ℂ → ℂ) (hφ : ContDiff ℝ ∞ φ) (hK : HasCompactSupport φ)
      (hS : tsupport φ ⊆ H) :
      (∫ z, Laplacian.laplacian φ z * u z) = (∫ z, φ z * V z * u z) +
        ∫ z, φ z * (0 : ℂ → ℂ) z := by
    have hW := original_initial_eisenstein_weak_equation_of_initial Γ C E hE j s hs φ hφ hK hS
    change (∫ z, u z * (-Laplacian.laplacian φ z)) = eigenvalue *
      ∫ z, u z * weightedCuspTest φ z at hW
    simp only [mul_neg,integral_neg] at hW
    calc
      _ = -(eigenvalue * ∫ z, u z * weightedCuspTest φ z) := by
        simp_rw [mul_comm (Laplacian.laplacian φ _) (u _)]
        linear_combination -hW
      _ = _ := by
        simp only [Pi.zero_apply,mul_zero,integral_zero,add_zero,← integral_const_mul,← integral_neg]
        apply integral_congr_ae
        exact ae_of_all _ fun z => by simp only [V,weightedCuspTest]; ring
  have hRegular (z : ℂ) (hz : z ∈ H) :
      ContDiffAt ℝ ∞ u z ∧ Laplacian.laplacian u z = V z * u z := by
    obtain ⟨r,hr,hBH,g,hg,hAE,hEq⟩ :=
      WP.Analysis.WeakElliptic.local_smooth_representative_of_locallyL2_forced_weak_tests hU hV
        contDiffOn_const (fun K hK hKH => local_memLp_of_continuousOn hu hK hKH) hTest z hz
    have hg' : ContDiff ℝ ∞ g := hg
    have hPoint := Measure.eqOn_open_of_ae_eq hAE Metric.isOpen_ball hg'.continuous.continuousOn (hu.mono hBH)
    have hBall : Metric.ball z r ∈ 𝓝 z := Metric.ball_mem_nhds z hr
    have hEq' : g =ᶠ[𝓝 z] u := by
      filter_upwards [hBall] with w hw
      exact hPoint hw
    refine ⟨hg'.contDiffAt.congr_of_eventuallyEq hEq'.symm,?_⟩
    have hAt := hEq (Metric.mem_ball_self hr)
    rw [← (InnerProductSpace.laplacian_congr_nhds hEq').eq_of_nhds,← hEq'.eq_of_nhds]
    change Laplacian.laplacian g z = V z * g z + (0 : ℂ) at hAt
    simpa using hAt
  refine ⟨fun z hz => (hRegular z hz).1.contDiffWithinAt,fun z => ?_⟩
  have hEq := (hRegular z z.im_pos).2
  have hEval : u (z : ℂ) = E j s (OrbitSurface.projection Γ z) := by
    simp only [u,ActualPDE.zeroExtendedLift,dite_eq_left (show 0 < (z : ℂ).im from z.im_pos)]
  change -(((z.im^2 : ℝ) : ℂ)) * Laplacian.laplacian u (z : ℂ) =
    eigenvalue * E j s (OrbitSurface.projection Γ z)
  rw [←hEval,hEq]
  change -(((z.im^2 : ℝ) : ℂ)) * (-eigenvalue * (((z.im^2 : ℝ) : ℂ))⁻¹ * u (z : ℂ)) =
    eigenvalue * u (z : ℂ)
  have hZ : ((z.im^2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 z.im_pos.ne')
  field_simp [hZ]

theorem original_initial_eisenstein_smooth_eigenfunction (hE : EisensteinIdentification Γ C E)
    (j : Fin C.count) (s : ℂ) (hs : 1 < s.re) :
    ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ (E j s)) H ∧
    ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ (E j s) z =
      s*(1-s)*E j s (OrbitSurface.projection Γ z) :=
  original_initial_eisenstein_smooth_eigenfunction_of_initial Γ C E hE.1 j s hs

#print axioms initial_eisenstein_zeroExtendedLift_continuousOn
#print axioms original_initial_eisenstein_smooth_eigenfunction

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
