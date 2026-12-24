import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.BallLiftIntegrals
import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.CoreEnergyDensity
import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.UpperHalfPlaneL2Area
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.QuotientCutoffPartition
import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.QuantitativeUpperPlaneCutoff

/-! Uniform Euclidean mass and gradient bounds for an actual graph on a single lift. -/

noncomputable section
set_option autoImplicit false
open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Task2.CriticalMoving.ActualOperator

open WP.Geometry.HyperbolicModel

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem norm_sq_complex_real_clm_le (L : ℂ →L[ℝ] ℂ) :
    ‖L‖ ^ 2 ≤ 2 * (‖L 1‖ ^ 2 + ‖L Complex.I‖ ^ 2) := by
  have hNorm : ‖L‖ ≤ ‖L 1‖ + ‖L Complex.I‖ := by
    apply L.opNorm_le_bound (add_nonneg (norm_nonneg _) (norm_nonneg _))
    intro z
    have hZ : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      apply Complex.ext <;> simp
    calc
      ‖L z‖ = ‖z.re • L 1 + z.im • L Complex.I‖ := by
        have h := congrArg L hZ
        rw [map_add, map_smul, map_smul] at h
        rw [h]
      _ ≤ ‖z.re • L 1‖ + ‖z.im • L Complex.I‖ := norm_add_le _ _
      _ ≤ (‖L 1‖ + ‖L Complex.I‖) * ‖z‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, add_mul,
          mul_comm ‖L 1‖, mul_comm ‖L Complex.I‖]
        exact add_le_add
          (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm z) (norm_nonneg _))
  exact (pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans
    (by nlinarith [sq_nonneg (‖L 1‖ - ‖L Complex.I‖)])

private theorem exists_integral_lift_closedBall_le_quotient (o : ℍ) (r : ℝ) :
    ∃ N : ℕ, ∀ f : OrbitSurface Γ → ℝ, Continuous f → (∀ p, 0 ≤ f p) →
      Integrable f (OrbitSurface.area Γ) →
      (∫ z in closedBall o r, f (OrbitSurface.projection Γ z)) ≤
        N * ∫ p, f p ∂OrbitSurface.area Γ := by
  obtain ⟨N, hN⟩ := exists_lintegral_lift_closedBall_le_quotient Γ o r
  refine ⟨N, fun f hf hPos hInt ↦ ?_⟩
  have hLocal : IntegrableOn (fun z : ℍ ↦ f (OrbitSurface.projection Γ z))
      (closedBall o r) volume :=
    (hf.comp (OrbitSurface.continuous_projection Γ)).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have h := hN (fun p ↦ ENNReal.ofReal (f p)) hf.measurable.ennreal_ofReal
  rw [← ofReal_integral_eq_lintegral_ofReal hLocal (ae_of_all _ (fun z ↦ hPos _)),
    ← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hPos),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)] at h
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Nat.cast_nonneg N) (integral_nonneg hPos))).mp h

private theorem integral_upper_y_sq_cancel_real (F : ℂ → ℝ) (hF : Measurable F)
    (hZero : ∀ z : ℂ, z.im ≤ 0 → F z = 0) :
    (∫ z : ℍ, z.im ^ 2 * F (z : ℂ)) = ∫ z : ℂ, F z := by
  have h := integral_upper_y_sq_cancel
    (fun z => (F z : ℂ)) (Complex.continuous_ofReal.measurable.comp hF)
    (fun z hz => by simp only [hZero z hz, Complex.ofReal_zero])
  have hc := congrArg Complex.re h
  simpa only [← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_re] using hc

set_option maxHeartbeats 2200000 in
private theorem surface_smooth_cutoff_bounds_of_controls (o : ℍ) (R C : ℝ)
    (χ : ℂ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχS : tsupport χ ⊆ ((↑) : ℍ → ℂ) '' closedBall o (R + 1))
    (a b y N : ℝ) (hN : 0 ≤ N)
    (ha : ∀ z ∈ closedBall o (R + 1), ‖(χ (z : ℂ) : ℂ)‖ ≤ a)
    (hb : ∀ z ∈ closedBall o (R + 1), ‖fderiv ℝ (fun w : ℂ => (χ w : ℂ)) (z : ℂ)‖ ≤ b)
    (hy : ∀ z ∈ closedBall o (R + 1), z.im ≤ y)
    (hIntBound : ∀ f : OrbitSurface Γ → ℝ, Continuous f → (∀ p, 0 ≤ f p) →
      Integrable f (OrbitSurface.area Γ) →
      (∫ z in closedBall o (R + 1), f (OrbitSurface.projection Γ z)) ≤
        N * ∫ p, f p ∂OrbitSurface.area Γ) :
      ∀ (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u),
      ‖hu.2.toLp u‖ ^ 2 ≤ C ^ 2 →
      ∀ e : ActualPDE.Surface Γ → ℝ, Continuous e → Integrable e (ActualPDE.surfaceArea Γ) →
        (∀ q, 0 ≤ e q) →
        (∀ z : ℍ, e (OrbitSurface.projection Γ z) =
          z.im ^ 2 * (‖fderiv ℝ (ActualPDE.zeroExtendedLift Γ u) (z : ℂ) 1‖ ^ 2 +
            ‖fderiv ℝ (ActualPDE.zeroExtendedLift Γ u) (z : ℂ) Complex.I‖ ^ 2)) →
        (∫ q, e q ∂ActualPDE.surfaceArea Γ) ≤ C ^ 2 →
        let F (z : ℂ) := (χ z : ℂ) * ActualPDE.zeroExtendedLift Γ u z
        ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ tsupport F ⊆ tsupport χ ∧
          (∫ z, ‖F z‖ ^ 2) ≤ N * (y ^ 2 * a ^ 2) * C ^ 2 ∧
          (∫ z, ‖fderiv ℝ F z‖ ^ 2) ≤ N * (4 * a ^ 2 + 2 * y ^ 2 * b ^ 2) * C ^ 2 := by
  let B := closedBall o (R + 1)
  let K := ((↑) : ℍ → ℂ) '' B
  have hK : IsCompact K := (isCompact_closedBall _ _).image UpperHalfPlane.continuous_coe
  have hKUp : K ⊆ ActualPDE.upperHalfPlaneSet := by rintro _ ⟨z, _, rfl⟩; exact z.im_pos
  have hχC : HasCompactSupport χ := hK.of_isClosed_subset (isClosed_tsupport _) hχS
  let X (z : ℂ) : ℂ := χ z
  have hX : ContDiff ℝ ∞ X := Complex.ofRealCLM.contDiff.comp hχ
  let P := y ^ 2 * a ^ 2
  let Q := 4 * a ^ 2
  let T := 2 * y ^ 2 * b ^ 2
  intro u hu huNorm e heC heI hePos heFormula heC₂
  let π := OrbitSurface.projection Γ
  let U := ActualPDE.zeroExtendedLift Γ u
  let F := X * U
  have hF : ContDiff ℝ ∞ F := contDiff_cutoff_mul_upper hχ (hχS.trans hKUp) hu.1
  have hFS : tsupport F ⊆ tsupport χ :=
    tsupport_mul_subset_left.trans (tsupport_comp_subset Complex.ofReal_zero χ)
  have hFC : HasCompactSupport F := hχC.of_isClosed_subset (isClosed_tsupport _) hFS
  have hU (z : ℍ) : U (z : ℂ) = u (π z) := by
    unfold U ActualPDE.zeroExtendedLift
    rw [dite_eq_left (show 0 < (z : ℂ).im from z.im_pos)]
  have huCont : Continuous u := (OrbitSurface.continuous_iff Γ u).mpr <| by
    have hUp := hu.1.continuousOn.comp_continuous UpperHalfPlane.continuous_coe (fun z ↦ z.im_pos)
    exact hUp.congr hU
  let m (p : ActualPDE.Surface Γ) := ‖u p‖ ^ 2
  have hmC : Continuous m := huCont.norm.pow 2
  have hmPos (p : ActualPDE.Surface Γ) : 0 ≤ m p := sq_nonneg _
  have hmI : Integrable m (ActualPDE.surfaceArea Γ) :=
    (memLp_two_iff_integrable_sq_norm hu.2.aestronglyMeasurable).1 hu.2
  have hmBound : ∫ p, m p ∂ActualPDE.surfaceArea Γ ≤ C ^ 2 := by
    rw [← complexLp_norm_sq_eq_integral hu.2]
    exact huNorm
  have hFD : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
  have hDerivZero {z : ℂ} (hz : z ∉ K) : fderiv ℝ F z = 0 := by
    have hFg : F =ᶠ[𝓝 z] 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz] with q hq
      exact image_eq_zero_of_notMem_tsupport (fun h ↦ hq (hχS (hFS h)))
    rw [hFg.fderiv_eq, fderiv_zero]
    rfl
  have hValueZero {z : ℂ} (hz : z ∉ K) : F z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hχS (hFS h)))
  have hRestrict {g : ℂ → ℝ} (hg : Continuous g) (hZero : ∀ z ∉ K, g z = 0) :
      (∫ z : ℂ, g z) = ∫ z in B, z.im ^ 2 * g (z : ℂ) := by
    rw [← integral_upper_y_sq_cancel_real g hg.measurable (fun z hz ↦
      hZero z (fun h ↦ (not_lt_of_ge hz) (hKUp h))),
      ← integral_indicator isClosed_closedBall.measurableSet]
    apply integral_congr_ae
    apply ae_of_all
    intro z
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]
      change z.im ^ 2 * g (z : ℂ) = 0
      have hN : (z : ℂ) ∉ K := by
        rintro ⟨w, hw, he⟩
        have h := UpperHalfPlane.coe_injective he
        exact hz (h ▸ hw)
      rw [hZero _ hN, mul_zero]
  have hBY (z : ℍ) (hz : z ∈ B) : z.im ^ 2 ≤ y ^ 2 := by
    apply pow_le_pow_left₀ z.im_pos.le _ 2
    exact hy z hz
  have hBX (z : ℍ) (hz : z ∈ B) : ‖X (z : ℂ)‖ ^ 2 ≤ a ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (ha z hz) 2
  have hBX' (z : ℍ) (hz : z ∈ B) : ‖fderiv ℝ X (z : ℂ)‖ ^ 2 ≤ b ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hb z hz) 2
  have hUp : IsOpen ActualPDE.upperHalfPlaneSet := isOpen_lt continuous_const Complex.continuous_im
  have hMassPoint (z : ℍ) (hz : z ∈ B) : z.im ^ 2 * ‖F (z : ℂ)‖ ^ 2 ≤ P * m (π z) := by
    rw [show F (z : ℂ) = X (z : ℂ) * U (z : ℂ) from rfl, norm_mul, mul_pow, hU, ← mul_assoc]
    have hYχ := mul_le_mul (hBY z hz) (hBX z hz) (sq_nonneg _) (sq_nonneg y)
    exact mul_le_mul_of_nonneg_right hYχ (sq_nonneg _)
  have hDerivPoint (z : ℍ) (hz : z ∈ B) :
      z.im ^ 2 * ‖fderiv ℝ F (z : ℂ)‖ ^ 2 ≤ Q * e (π z) + T * m (π z) := by
    have hD : DifferentiableAt ℝ U (z : ℂ) :=
      (hu.1.differentiableOn (by simp) _ z.im_pos).differentiableAt (hUp.mem_nhds z.im_pos)
    have hX' : DifferentiableAt ℝ X (z : ℂ) := hX.differentiable (by simp) _
    have hRule := fderiv_mul hX' hD
    change fderiv ℝ F (z : ℂ) = X (z : ℂ) • fderiv ℝ U (z : ℂ) +
      U (z : ℂ) • fderiv ℝ X (z : ℂ) at hRule
    have hTri := norm_add_le (X (z : ℂ) • fderiv ℝ U (z : ℂ))
      (U (z : ℂ) • fderiv ℝ X (z : ℂ))
    rw [← hRule, norm_smul, norm_smul] at hTri
    have hSq := pow_le_pow_left₀ (norm_nonneg _) hTri 2
    have h0 := norm_sq_complex_real_clm_le (fderiv ℝ U (z : ℂ))
    have h1 : ‖fderiv ℝ F (z : ℂ)‖ ^ 2 ≤
        2 * (a ^ 2 * (2 * (‖fderiv ℝ U (z : ℂ) 1‖ ^ 2 +
          ‖fderiv ℝ U (z : ℂ) Complex.I‖ ^ 2)) + b ^ 2 * ‖U (z : ℂ)‖ ^ 2) := by
      refine hSq.trans ?_
      have hA := mul_le_mul (hBX z hz) h0 (sq_nonneg _) (sq_nonneg a)
      have hB := mul_le_mul_of_nonneg_left (hBX' z hz) (sq_nonneg ‖U (z : ℂ)‖)
      nlinarith only [hA, hB, sq_nonneg (‖X (z : ℂ)‖ * ‖fderiv ℝ U (z : ℂ)‖ -
        ‖U (z : ℂ)‖ * ‖fderiv ℝ X (z : ℂ)‖)]
    refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans ?_
    rw [heFormula, show m (π z) = ‖u (π z)‖ ^ 2 from rfl, hU]
    dsimp only [Q, T]
    have hyBound := mul_le_mul_of_nonneg_right (hBY z hz)
      (show 0 ≤ 2 * b ^ 2 * ‖u (π z)‖ ^ 2 by positivity)
    linarith only [hyBound]
  have hIntegrate {g : ℂ → ℝ} (hg : Continuous g) (hGzero : ∀ z ∉ K, g z = 0)
      {f : ActualPDE.Surface Γ → ℝ} (hf : Continuous f) (hfPos : ∀ p, 0 ≤ f p)
      (hfI : Integrable f (ActualPDE.surfaceArea Γ))
      (hPoint : ∀ z ∈ B, z.im ^ 2 * g (z : ℂ) ≤ f (π z)) :
      (∫ z : ℂ, g z) ≤ N * ∫ p, f p ∂ActualPDE.surfaceArea Γ := by
    rw [hRestrict hg hGzero]
    have hCont : Continuous (fun z : ℍ ↦ z.im ^ 2 * g (z : ℂ)) :=
      (UpperHalfPlane.continuous_im.pow 2).mul (hg.comp UpperHalfPlane.continuous_coe)
    have hfL : Continuous (f ∘ π) := hf.comp (OrbitSurface.continuous_projection Γ)
    exact (setIntegral_mono_on (hCont.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
      (hfL.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
      isClosed_closedBall.measurableSet hPoint).trans (hIntBound f hf hfPos hfI)
  refine ⟨hF, hFC, hFS, ?_, ?_⟩
  · have hM := hIntegrate (hF.continuous.norm.pow 2) (fun z hz ↦ by simp [hValueZero hz])
      (hmC.const_mul P) (fun p ↦ mul_nonneg (by positivity) (hmPos p)) (hmI.const_mul P)
      hMassPoint
    rw [integral_const_mul] at hM
    exact hM.trans (by calc
      _ ≤ N * (P * C ^ 2) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hmBound (by positivity)) hN
      _ = _ := by ring)
  · have hD := hIntegrate (hFD.norm.pow 2) (fun z hz ↦ by simp [hDerivZero hz])
      ((heC.const_mul Q).add (hmC.const_mul T))
      (fun p ↦ add_nonneg (mul_nonneg (by positivity) (hePos p))
        (mul_nonneg (by positivity) (hmPos p)))
      ((heI.const_mul Q).add (hmI.const_mul T)) hDerivPoint
    change (∫ z, ‖fderiv ℝ F z‖ ^ 2) ≤
      N * ∫ p, Q * e p + T * m p ∂ActualPDE.surfaceArea Γ at hD
    rw [integral_add (heI.const_mul Q) (hmI.const_mul T), integral_const_mul,
      integral_const_mul] at hD
    exact hD.trans (by calc
      _ ≤ N * (Q * C ^ 2 + T * C ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left heC₂ (by positivity))
          (mul_le_mul_of_nonneg_left hmBound (by positivity))) hN
      _ = _ := by ring)

/-- One cutoff in the upper plane converts bounded actual mass and gradient
energy to uniform Euclidean mass and gradient bounds on a fixed lift. -/
theorem exists_surface_smooth_cutoff_bounds (o : ℍ) (R C : ℝ) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧
      tsupport χ ⊆ ((↑) : ℍ → ℂ) '' closedBall o (R + 1) ∧
      (∀ z : ℍ, z ∈ closedBall o R → χ (z : ℂ) = 1) ∧
      ∃ M E : ℝ, 0 ≤ M ∧ 0 ≤ E ∧
      ∀ (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u),
        ‖hu.2.toLp u‖ ^ 2 ≤ C ^ 2 →
        ∀ e : ActualPDE.Surface Γ → ℝ, Continuous e → Integrable e (ActualPDE.surfaceArea Γ) →
          (∀ q, 0 ≤ e q) →
          (∀ z : ℍ, e (OrbitSurface.projection Γ z) =
            z.im ^ 2 * (‖fderiv ℝ (ActualPDE.zeroExtendedLift Γ u) (z : ℂ) 1‖ ^ 2 +
              ‖fderiv ℝ (ActualPDE.zeroExtendedLift Γ u) (z : ℂ) Complex.I‖ ^ 2)) →
          (∫ q, e q ∂ActualPDE.surfaceArea Γ) ≤ C ^ 2 →
          let F (z : ℂ) := (χ z : ℂ) * ActualPDE.zeroExtendedLift Γ u z
          ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ tsupport F ⊆ tsupport χ ∧
            (∫ z, ‖F z‖ ^ 2) ≤ M ∧ (∫ z, ‖fderiv ℝ F z‖ ^ 2) ≤ E := by
  let B := closedBall o (R + 1)
  let K := ((↑) : ℍ → ℂ) '' B
  obtain ⟨χ,hχ,hχS,hχOne,_⟩ := exists_upperBall_smooth_cutoff o R
  have hK : IsCompact K := (isCompact_closedBall _ _).image UpperHalfPlane.continuous_coe
  let X (z : ℂ) : ℂ := χ z
  have hX : ContDiff ℝ ∞ X := Complex.ofRealCLM.contDiff.comp hχ
  obtain ⟨a,ha⟩ := hK.exists_bound_of_continuousOn hX.continuous.continuousOn
  obtain ⟨b,hb⟩ := hK.exists_bound_of_continuousOn (hX.continuous_fderiv (by simp)).continuousOn
  obtain ⟨y,hy⟩ := hK.exists_bound_of_continuousOn Complex.continuous_im.continuousOn
  obtain ⟨N,hIntBound⟩ := exists_integral_lift_closedBall_le_quotient Γ o (R + 1)
  refine ⟨χ,hχ,hχS,hχOne,(N : ℝ) * (y^2*a^2) * C^2,
    (N : ℝ) *(4*a^2+2*y^2*b^2) * C^2,by positivity,by positivity,?_⟩
  apply surface_smooth_cutoff_bounds_of_controls Γ o R C χ hχ hχS a b y N
    (Nat.cast_nonneg _) _ _ _ hIntBound
  · exact fun z hz => ha _ (mem_image_of_mem _ hz)
  · exact fun z hz => hb _ (mem_image_of_mem _ hz)
  · intro z hz
    have h := hy _ (mem_image_of_mem ((↑) : ℍ → ℂ) hz)
    change ‖(z : ℂ).im‖ ≤ y at h
    rwa [Real.norm_eq_abs,abs_of_pos (show 0 < (z : ℂ).im from z.im_pos)] at h

/-- An actual quotient gradient bound transfers to the flat cutoff lift
with at most exponential growth in the hyperbolic radius. -/
theorem exists_surface_smooth_cutoff_exponential_energy :
    ∃ A : ℝ, 0 < A ∧ ∀ R : ℝ, 0 ≤ R → ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧
      tsupport χ ⊆ ((↑) : ℍ → ℂ) '' closedBall UpperHalfPlane.I (R + 1) ∧
      (∀ z : ℍ, z ∈ closedBall UpperHalfPlane.I R → χ (z : ℂ) = 1) ∧
      ∀ (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
        (C : ℝ), ‖hu.2.toLp u‖ ^ 2 ≤ C ^ 2 →
        ∀ e : ActualPDE.Surface Γ → ℝ, Continuous e → Integrable e (ActualPDE.surfaceArea Γ) →
          (∀ q, 0 ≤ e q) →
          (∀ z : ℍ, e (OrbitSurface.projection Γ z) =
            z.im ^ 2 * (‖fderiv ℝ (ActualPDE.zeroExtendedLift Γ u) (z : ℂ) 1‖ ^ 2 +
              ‖fderiv ℝ (ActualPDE.zeroExtendedLift Γ u) (z : ℂ) Complex.I‖ ^ 2)) →
          (∫ q, e q ∂ActualPDE.surfaceArea Γ) ≤ C ^ 2 →
          let F (z : ℂ) := (χ z : ℂ) * ActualPDE.zeroExtendedLift Γ u z
          ContDiff ℝ ∞ F ∧ tsupport F ⊆ closedBall 0 (Real.exp (R+1)) ∧
            (∫ z, ‖fderiv ℝ F z‖ ^ 2) ≤ A * Real.exp (6*(R+1)) * C^2 := by
  obtain ⟨B,hB,hCut⟩ := exists_upper_ball_cutoff_exponential_derivative
  obtain ⟨N,hN,hFold⟩ := integral_lift_closedBall_le_exponential Γ UpperHalfPlane.I
  refine ⟨N * (4+2*B^2),by positivity,fun R hR => ?_⟩
  obtain ⟨χ,hχ,hχS,hχOne,hχRange,hχDeriv⟩ := hCut R hR
  refine ⟨χ,hχ,hχS,hχOne,?_⟩
  intro u hu C huC e heC heI hePos heEq heBound
  let y := Real.exp (R + 1)
  have hY : ∀ z ∈ closedBall UpperHalfPlane.I (R + 1), z.im ≤ y :=
    fun z hz => (Complex.im_le_norm (z : ℂ)).trans (norm_coe_le_exp_of_mem_ball_I hz)
  have hA : ∀ z ∈ closedBall UpperHalfPlane.I (R + 1), ‖(χ (z : ℂ) : ℂ)‖ ≤ 1 := by
    intro z _
    rw [Complex.norm_of_nonneg (hχRange _).1]
    exact (hχRange _).2
  have hD : ∀ z ∈ closedBall UpperHalfPlane.I (R + 1),
      ‖fderiv ℝ (fun w : ℂ => (χ w : ℂ)) (z : ℂ)‖ ≤ B*y := by
    intro z _
    have h := (Complex.ofRealCLM.hasFDerivAt.comp (z : ℂ)
      ((hχ.differentiable (by simp) _).hasFDerivAt)).fderiv
    rw [show fderiv ℝ (fun w : ℂ => (χ w : ℂ)) (z : ℂ) = _ from h]
    have hNorm := Complex.ofRealCLM.opNorm_comp_le (fderiv ℝ χ (z : ℂ))
    rw [Complex.ofRealCLM_norm,one_mul] at hNorm
    exact hNorm.trans (hχDeriv _)
  obtain ⟨hF,_,hS,_,hEnergy⟩ := surface_smooth_cutoff_bounds_of_controls Γ
    UpperHalfPlane.I R C χ hχ hχS 1 (B*y) y (N * Real.exp (2*(R+1)))
    (by positivity) hA hD hY (hFold _ (by positivity)) u hu huC e heC heI hePos heEq heBound
  refine ⟨hF,(hS.trans hχS).trans ?_,hEnergy.trans ?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    exact norm_coe_le_exp_of_mem_ball_I hz
  · have hy₁ : 1 ≤ y := Real.one_le_exp_iff.mpr (by positivity)
    have hPow : 1 ≤ y^4 := one_le_pow₀ hy₁
    have hCoe : 4 * (1 : ℝ)^2 + 2*y^2*(B*y)^2 ≤ (4+2*B^2)*y^4 := by
      nlinarith only [hPow]
    have hExp : Real.exp (2*(R+1))*y^4 = Real.exp (6*(R+1)) := by
      dsimp only [y]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      norm_num
      ring
    calc
      _ ≤ (N * Real.exp (2*(R+1))) * ((4+2*B^2)*y^4) * C^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCoe (by positivity)) (sq_nonneg _)
      _ = _ := by rw [← hExp]; ring

/-- One cutoff in the original upper plane covers the entire prescribed
quotient ball. Applied to the actual compact graph, its Euclidean lift has
a uniform compact support and uniform mass and first derivative bounds. -/
theorem exists_compact_core_cutoff_bounds (o : ℍ) (R C : ℝ) (hC : 0 ≤ C) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧
      tsupport χ ⊆ ((↑) : ℍ → ℂ) '' closedBall o (R + 1) ∧
      (∀ z : ℍ, z ∈ closedBall o R → χ (z : ℂ) = 1) ∧
      ∃ M E : ℝ, 0 ≤ M ∧ 0 ≤ E ∧
      ∀ p : H Γ × H Γ, p ∈ compactCorePairs Γ → ‖p.1‖ ≤ C → ‖p.2‖ ≤ C →
        ∃ (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u),
          hu.2.toLp u = p.1 ∧
          let F (z : ℂ) := (χ z : ℂ) * ActualPDE.zeroExtendedLift Γ u z
          ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ tsupport F ⊆ tsupport χ ∧
            (∫ z, ‖F z‖ ^ 2) ≤ M ∧ (∫ z, ‖fderiv ℝ F z‖ ^ 2) ≤ E := by
  obtain ⟨χ, hχ, hχS, hχOne, M, E, hM, hE, hBound⟩ :=
    exists_surface_smooth_cutoff_bounds Γ o R C
  refine ⟨χ, hχ, hχS, hχOne, M, E, hM, hE, ?_⟩
  intro p hp hp₀ hp₁
  obtain ⟨u, v, hu, hv, huC, hEq, huP, hvP⟩ := hp
  obtain ⟨e, heC, heSupp, hePos, heFormula, heBound⟩ :=
    exists_compactCore_energy_density Γ p hu hv huC hEq huP hvP
  have huNorm : ‖hu.2.toLp u‖ ^ 2 ≤ C ^ 2 := by
    rw [huP]
    exact pow_le_pow_left₀ (norm_nonneg _) hp₀ 2
  have heI : Integrable e (ActualPDE.surfaceArea Γ) :=
    heC.integrable_of_hasCompactSupport heSupp
  have heC' : (∫ q, e q ∂ActualPDE.surfaceArea Γ) ≤ C ^ 2 := by
    rw [pow_two]
    exact heBound.trans (mul_le_mul hp₀ hp₁ (norm_nonneg _) hC)
  exact ⟨u, hu, huP, hBound u hu huNorm e heC heI hePos heFormula heC'⟩

end WP.V5.Task2.CriticalMoving.ActualOperator
