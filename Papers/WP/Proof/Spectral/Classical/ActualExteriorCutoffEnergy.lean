import Papers.WP.Proof.Spectral.ActualCuspSubquarter.CompactPlateau
import Papers.WP.Proof.Spectral.ActualCuspSubquarter.CutoffProduct
import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.CoreEnergyPairing

/-! Exterior cutoffs of actual compact tests with an arbitrarily small
relative energy error and a fixed compact mass error. -/

noncomputable section
set_option autoImplicit false

open Filter Set MeasureTheory Function
open scoped UpperHalfPlane MatrixGroups Topology ContDiff

namespace WP.V5.Spectral.Classical

open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel

private theorem square_add_le_young (δ a b : ℝ) (hδ : 0 < δ) :
    (a + b) ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2 := by
  have hPos : 0 ≤ (δ * a - b) ^ 2 / δ := div_nonneg (sq_nonneg _) hδ.le
  have hEq : (δ * a - b) ^ 2 / δ = δ * a ^ 2 - 2 * a * b + δ⁻¹ * b ^ 2 := by
    field_simp [hδ.ne']
    ring
  rw [hEq] at hPos
  nlinarith only [hPos]

variable (Γ : Subgroup SL(2, ℝ))

private theorem zeroLift_mul (f g : ActualPDE.Surface Γ → ℂ) :
    ActualPDE.zeroExtendedLift Γ (fun q => f q * g q) =
      ActualPDE.zeroExtendedLift Γ f * ActualPDE.zeroExtendedLift Γ g := by
  funext z
  unfold ActualPDE.zeroExtendedLift
  by_cases h : 0 < z.im
  · simp only [Pi.mul_apply, dite_eq_left h]
  · simp only [Pi.mul_apply, dite_eq_right h, mul_zero]

private theorem weighted_gradient_mul_bound
    (δ : ℝ) (hδ : 0 < δ) (w u : ActualPDE.Surface Γ → ℂ)
    (hW : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ w) UpperHalfPlane.upperHalfPlaneSet)
    (hU : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (hV : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ (fun q => w q * u q)) UpperHalfPlane.upperHalfPlaneSet)
    (q : OrbitSurface Γ) (hwq : ‖w q‖ ≤ 1) :
    complexSurfaceGradientDensity Γ (fun q => w q * u q) hV q ≤
      (1 + δ) * complexSurfaceGradientDensity Γ u hU q +
      (1 + δ⁻¹) * ‖u q‖ ^ 2 * complexSurfaceGradientDensity Γ w hW q := by
  obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ q
  let F := ActualPDE.zeroExtendedLift Γ w
  let G := ActualPDE.zeroExtendedLift Γ u
  let p : ℂ := z
  have hp : p ∈ UpperHalfPlane.upperHalfPlaneSet := z.im_pos
  have hF : DifferentiableAt ℝ F p := (hW.differentiableOn (by simp)).differentiableAt
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hp)
  have hG : DifferentiableAt ℝ G p := (hU.differentiableOn (by simp)).differentiableAt
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hp)
  have hFz : F p = w (OrbitSurface.projection Γ z) := dite_eq_left z.im_pos
  have hGz : G p = u (OrbitSurface.projection Γ z) := dite_eq_left z.im_pos
  have hBound : ‖F p‖ ≤ 1 := hFz.symm ▸ hwq
  have hD (a : ℂ) : ‖fderiv ℝ (F * G) p a‖ ^ 2 ≤
      (1 + δ) * ‖fderiv ℝ G p a‖ ^ 2 + (1 + δ⁻¹) * ‖G p‖ ^ 2 * ‖fderiv ℝ F p a‖ ^ 2 := by
    rw [fderiv_mul hF hG]
    change ‖F p • (fderiv ℝ G p a) + G p • (fderiv ℝ F p a)‖ ^ 2 ≤ _
    have h := norm_add_le (F p • (fderiv ℝ G p a)) (G p • (fderiv ℝ F p a))
    simp only [norm_smul] at h
    have h' := h.trans (add_le_add (mul_le_of_le_one_left (norm_nonneg _) hBound) le_rfl)
    calc
      _ ≤ (‖fderiv ℝ G p a‖ + ‖G p‖ * ‖fderiv ℝ F p a‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h' 2
      _ ≤ (1 + δ) * ‖fderiv ℝ G p a‖ ^ 2 +
          (1 + δ⁻¹) * (‖G p‖ * ‖fderiv ℝ F p a‖) ^ 2 := square_add_le_young δ _ _ hδ
      _ = _ := by ring
  rw [complexSurfaceGradientDensity_projection, complexSurfaceGradientDensity_projection,
    complexSurfaceGradientDensity_projection, zeroLift_mul, ← hGz]
  change z.im ^ 2 * (‖fderiv ℝ (F * G) p 1‖ ^ 2 + ‖fderiv ℝ (F * G) p Complex.I‖ ^ 2) ≤
    (1 + δ) * (z.im ^ 2 * (‖fderiv ℝ G p 1‖ ^ 2 + ‖fderiv ℝ G p Complex.I‖ ^ 2)) +
    (1 + δ⁻¹) * ‖G p‖ ^ 2 * (z.im ^ 2 * (‖fderiv ℝ F p 1‖ ^ 2 + ‖fderiv ℝ F p Complex.I‖ ^ 2))
  exact (mul_le_mul_of_nonneg_left (add_le_add (hD 1) (hD Complex.I)) (sq_nonneg _)).trans_eq (by ring)

variable [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem compact_gradient_integrable (u : ActualPDE.Surface Γ → ℂ)
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (hK : HasCompactSupport u) :
    Integrable (complexSurfaceGradientDensity Γ u hu) (OrbitSurface.area Γ) := by
  let E := complexSurfaceGradientDensity Γ u hu
  have hZ (q : OrbitSurface Γ) (hq : q ∉ tsupport u) : E q = 0 :=
    ActualOperator.complexSurfaceGradientDensity_eq_zero_of_notMem_tsupport Γ u hu q hq
  have hE : HasCompactSupport E := hK.isCompact.of_isClosed_subset (isClosed_tsupport E)
    (closure_minimal (fun q hq => by_contra fun hn => hq (hZ q hn)) (isClosed_tsupport u))
  exact (continuous_complexSurfaceGradientDensity Γ u hu).integrable_of_hasCompactSupport hE

/-- A fixed compact control region for genuine exterior cutoff tests. The extra
energy coefficient can be any `1+δ` with `δ>0`. -/
theorem actual_exterior_cutoff_energy
    (O : Set (OrbitSurface Γ)) (hCompact : IsCompact Oᶜ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : Set (OrbitSurface Γ), IsCompact K ∧ ∃ B : ℝ, 0 ≤ B ∧
      ∀ (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u),
        HasCompactSupport u →
        ∃ (v : ActualPDE.Surface Γ → ℂ) (hv : ActualPDE.IsSmoothSquareIntegrable Γ v),
          HasCompactSupport v ∧ tsupport v ⊆ O ∧
          (∫ q, ‖u q‖ ^ 2 ∂OrbitSurface.area Γ) ≤
            (∫ q, ‖v q‖ ^ 2 ∂OrbitSurface.area Γ) + ∫ q in K, ‖u q‖ ^ 2 ∂OrbitSurface.area Γ ∧
          let u₁ : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u)
            UpperHalfPlane.upperHalfPlaneSet := hu.1.of_le (by simp)
          let v₁ : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ v)
            UpperHalfPlane.upperHalfPlaneSet := hv.1.of_le (by simp)
          (∫ q, complexSurfaceGradientDensity Γ v v₁ q ∂OrbitSurface.area Γ) ≤
            (1 + δ) * (∫ q, complexSurfaceGradientDensity Γ u u₁ q ∂OrbitSurface.area Γ) +
              B * (∫ q in K, ‖u q‖ ^ 2 ∂OrbitSurface.area Γ) := by
  classical
  let o := OrbitSurface.projection Γ UpperHalfPlane.I
  obtain ⟨R, hR⟩ := hCompact.isBounded.subset_closedBall o
  let L := Metric.closedBall o (R + 1)
  have hL : IsCompact L := isCompact_closedBall _ _
  obtain ⟨φ, hφ, hφK, _, h01, hOne, hφS⟩ :=
    ActualOperator.exists_compact_quotient_smooth_plateau Γ hL isOpen_univ (subset_univ _)
  let K := tsupport φ
  let χ (q : OrbitSurface Γ) : ℂ := φ q
  let w (q : OrbitSurface Γ) : ℂ := 1 - χ q
  have hχC : Continuous χ := Complex.continuous_ofReal.comp hφ
  have hWC : Continuous w := continuous_const.sub hχC
  have hWNorm (q : OrbitSurface Γ) : ‖w q‖ ≤ 1 := by
    change ‖(1 : ℂ) - (φ q : ℂ)‖ ≤ 1
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (h01 q).2)]
    linarith [(h01 q).1]
  have hWEq (z : ℂ) (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
      ActualPDE.zeroExtendedLift Γ w z = 1 - ActualPDE.zeroExtendedLift Γ χ z := by
    have hz' : 0 < z.im := hz
    simp only [ActualPDE.zeroExtendedLift, dite_eq_left hz', w]
  have hWS : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ w) UpperHalfPlane.upperHalfPlaneSet :=
    ((contDiff_const.contDiffOn).sub hφS).congr hWEq
  let w₁ : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ w) UpperHalfPlane.upperHalfPlaneSet :=
    hWS.of_le (by simp)
  let χ₁ : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ χ) UpperHalfPlane.upperHalfPlaneSet :=
    hφS.of_le (by simp)
  let Ew := complexSurfaceGradientDensity Γ w w₁
  have hWGrad (q : OrbitSurface Γ) : Ew q = complexSurfaceGradientDensity Γ χ χ₁ q := by
    obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ q
    have hZ : (z : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet := z.im_pos
    have hN := UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hZ
    have hEve : ActualPDE.zeroExtendedLift Γ w =ᶠ[𝓝 (z : ℂ)]
        (fun y : ℂ => 1 - ActualPDE.zeroExtendedLift Γ χ y) :=
      Filter.mem_of_superset hN hWEq
    have hD := ((hasFDerivAt_const (1 : ℂ) (z : ℂ)).sub
      ((χ₁.contDiffAt hN).differentiableAt (by simp)).hasFDerivAt).fderiv
    change fderiv ℝ (fun y : ℂ => 1 - ActualPDE.zeroExtendedLift Γ χ y) (z : ℂ) = _ at hD
    dsimp only [Ew]
    rw [complexSurfaceGradientDensity_projection, complexSurfaceGradientDensity_projection,
      hEve.fderiv_eq, hD]
    simp
  have hWZero (q : OrbitSurface Γ) (hq : q ∉ K) : Ew q = 0 := by
    rw [hWGrad]
    apply ActualOperator.complexSurfaceGradientDensity_eq_zero_of_notMem_tsupport
    intro hχq
    apply hq
    have hSub : Function.support χ ⊆ Function.support φ := by
      intro p hp hz
      exact hp (by simp [χ, hz])
    exact closure_mono hSub hχq
  obtain ⟨C, hC⟩ := hφK.isCompact.exists_bound_of_continuousOn
    (continuous_complexSurfaceGradientDensity Γ w w₁).continuousOn
  let B := (1 + δ⁻¹) * max C 0
  refine ⟨K, hφK.isCompact, B, by dsimp [B]; positivity, ?_⟩
  intro u hu huK
  let v (q : OrbitSurface Γ) := w q * u q
  have hvK : HasCompactSupport v := huK.isCompact.of_isClosed_subset (isClosed_tsupport v)
    tsupport_mul_subset_right
  have hvZero (q : OrbitSurface Γ) (hq : q ∈ L) : v q = 0 := by
    simp [v, w, χ, hOne q hq]
  have hvOU : tsupport v ⊆ O := by
    intro q hq
    by_contra hn
    have hBall : q ∈ Metric.ball o (R + 1) := Metric.closedBall_subset_ball (lt_add_one _) (hR hn)
    have hBallZero (x : OrbitSurface Γ) (hx : x ∈ Metric.ball o (R + 1)) : x ∉ support v :=
      fun h => h (hvZero x (Metric.ball_subset_closedBall hx))
    apply closure_minimal (s := support v) (t := (Metric.ball o (R + 1))ᶜ)
      (fun x hx hxb => hBallZero x hxb hx) Metric.isOpen_ball.isClosed_compl hq hBall
  have huC : Continuous u := (OrbitSurface.continuous_iff Γ u).mpr
    ((hu.1.continuousOn.comp_continuous UpperHalfPlane.continuous_coe
      (fun z : ℍ => z.im_pos)).congr (fun z => dite_eq_left z.im_pos))
  have hvC : Continuous v := hWC.mul huC
  have hvS : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ v) UpperHalfPlane.upperHalfPlaneSet := by
    rw [show v = fun q => w q * u q from rfl, zeroLift_mul]
    exact hWS.mul hu.1
  let hv : ActualPDE.IsSmoothSquareIntegrable Γ v := ⟨hvS, hvC.memLp_of_hasCompactSupport hvK⟩
  refine ⟨v, hv, hvK, hvOU, ?_, ?_⟩
  · let m (q : OrbitSurface Γ) := ‖u q‖ ^ 2
    let n (q : OrbitSurface Γ) := ‖v q‖ ^ 2
    have hm : Integrable m (OrbitSurface.area Γ) :=
      (memLp_two_iff_integrable_sq_norm hu.2.aestronglyMeasurable).mp hu.2
    have hn : Integrable n (OrbitSurface.area Γ) :=
      (memLp_two_iff_integrable_sq_norm hv.2.aestronglyMeasurable).mp hv.2
    have hPoint (q : OrbitSurface Γ) : m q ≤ n q + K.indicator m q := by
      by_cases hq : q ∈ K
      · rw [Set.indicator_of_mem hq]
        exact le_add_of_nonneg_left (sq_nonneg _)
      · have hφ0 : φ q = 0 := image_eq_zero_of_notMem_tsupport hq
        simp [K, m, n, v, w, χ, hφ0, Set.indicator_of_notMem hq]
    have hInt := integral_mono hm (hn.add (hm.indicator hφK.isCompact.isClosed.measurableSet)) hPoint
    change (∫ q, m q ∂OrbitSurface.area Γ) ≤ ∫ q, n q + K.indicator m q ∂OrbitSurface.area Γ at hInt
    rw [integral_add hn (hm.indicator hφK.isCompact.isClosed.measurableSet),
      integral_indicator hφK.isCompact.isClosed.measurableSet] at hInt
    exact hInt
  · intro u₁ v₁
    let Eu := complexSurfaceGradientDensity Γ u u₁
    let Ev := complexSurfaceGradientDensity Γ v v₁
    let m (q : OrbitSurface Γ) := ‖u q‖ ^ 2
    have hm : Integrable m (OrbitSurface.area Γ) :=
      (memLp_two_iff_integrable_sq_norm hu.2.aestronglyMeasurable).mp hu.2
    have hUi : Integrable Eu (OrbitSurface.area Γ) := compact_gradient_integrable Γ u u₁ huK
    have hVi : Integrable Ev (OrbitSurface.area Γ) := compact_gradient_integrable Γ v v₁ hvK
    have hPoint (q : OrbitSurface Γ) : Ev q ≤ (1 + δ) * Eu q + B * K.indicator m q := by
      have hMain := weighted_gradient_mul_bound Γ δ hδ w u w₁ u₁ v₁ q (hWNorm q)
      change Ev q ≤ (1 + δ) * Eu q + (1 + δ⁻¹) * m q * Ew q at hMain
      by_cases hq : q ∈ K
      · rw [Set.indicator_of_mem hq]
        have hUp : Ew q ≤ max C 0 :=
          (le_abs_self _).trans ((hC q hq).trans (le_max_left _ _))
        apply hMain.trans (add_le_add le_rfl ?_)
        exact (mul_le_mul_of_nonneg_left hUp (by dsimp [m]; positivity)).trans_eq (by dsimp [B]; ring)
      · rw [Set.indicator_of_notMem hq]
        simpa only [hWZero q hq, mul_zero, add_zero] using hMain
    have hKi : Integrable (K.indicator m) (OrbitSurface.area Γ) :=
      hm.indicator hφK.isCompact.isClosed.measurableSet
    have hInt := integral_mono hVi ((hUi.const_mul (1 + δ)).add (hKi.const_mul B)) hPoint
    change (∫ q, Ev q ∂OrbitSurface.area Γ) ≤
      ∫ q, (1 + δ) * Eu q + B * K.indicator m q ∂OrbitSurface.area Γ at hInt
    rw [integral_add (hUi.const_mul (1 + δ)) (hKi.const_mul B), integral_const_mul,
      integral_const_mul, integral_indicator hφK.isCompact.isClosed.measurableSet] at hInt
    exact hInt

end WP.V5.Spectral.Classical
