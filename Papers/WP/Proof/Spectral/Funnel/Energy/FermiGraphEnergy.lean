import Papers.WP.Proof.Spectral.Funnel.Energy.RadialGraphEnergy
import Papers.WP.Proof.Spectral.Funnel.Energy.SurfaceTailParseval
import Papers.WP.Proof.Spectral.Funnel.Energy.SurfaceModalResidual

/-! The physical all-mode local graph estimate on a real embedded funnel.
It applies to arbitrary smooth graph approximants rather than eigenstates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.FunnelModes

open Set Filter MeasureTheory WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open WP.V5.Stage1.MarkedQuotientTransport
open scoped UpperHalfPlane MatrixGroups _root_.Topology

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The summed local radial derivative energy is bounded by the actual
quotient graph norm. This bound is independent of the number of modes. -/
theorem actual_fermi_graph_derivative_estimate
    (u d : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (hd : MemLp d 2 (OrbitSurface.area Γ))
    (hdiff : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z = d (OrbitSurface.projection Γ z))
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (a b : ℝ) (hab : a ≤ b)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi a ×ˢ Ico (0 : ℝ) 1)))
    (ζ : ℝ → ℝ) (hζ : ContDiff ℝ 1 ζ) (hζa : ζ a = 0) (hζb : ζ b = 0)
    (K : ℝ) (hζbound : ∀ r ∈ Icc a b, |ζ r| ≤ 1)
    (hDζbound : ∀ r ∈ Icc a b, |deriv ζ r| ≤ K) :
    let s := translationLength (γ : SL(2, ℝ))
    let v := complexConjugatedFermiPullback Γ u (conjugator γ hγ) s
    let bₘ (m : ℤ) (r : ℝ) := Real.sqrt (s * Real.cosh r) • actualRadialCoefficient v m r
    let E (m : ℤ) := ∫ r in a..b, ζ r ^ 2 * ‖deriv (bₘ m) r‖ ^ 2
    Summable E ∧ (∑' m : ℤ, E m) ≤
      (1+4*K^2) * (∫ z, ‖u z‖^2 ∂OrbitSurface.area Γ) + ∫ z, ‖d z‖^2 ∂OrbitSurface.area Γ := by
  dsimp only
  let s := translationLength (γ : SL(2, ℝ))
  let A := conjugator γ hγ
  let v := complexConjugatedFermiPullback Γ u A s
  let D := complexConjugatedFermiPullback Γ d A s
  let bₘ (m : ℤ) (r : ℝ) := Real.sqrt (s * Real.cosh r) • actualRadialCoefficient v m r
  let dₘ (m : ℤ) (r : ℝ) := Real.sqrt (s * Real.cosh r) • actualRadialCoefficient D m r
  let E (m : ℤ) := ∫ r in a..b, ζ r ^ 2 * ‖deriv (bₘ m) r‖ ^ 2
  let U (m : ℤ) := ∫ r in Ioi a, ‖bₘ m r‖^2
  let L (m : ℤ) := ∫ r in Ioi a, ‖dₘ m r‖^2
  let q (m : ℤ) (r : ℝ) :=
    (1/2 : ℝ)^2 + (1/4 + 4*Real.pi^2*(m:ℝ)^2/s^2) / Real.cosh r^2
  let T := OrbitSurface.projection Γ ''
    ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi a ×ˢ Ico (0 : ℝ) 1))
  let C := 1+4*K^2
  have hs : 0 < s := translationLength_pos _ hγ
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hQc (m : ℤ) : Continuous (q m) :=
    continuous_const.add (continuous_const.div (Real.continuous_cosh.pow 2)
      (fun x => pow_ne_zero _ (Real.cosh_pos x).ne'))
  have hv := (actual_fermi_laplacian_expression Γ u hu A s hs).1
  have hDc : Continuous d := by
    apply (OrbitSurface.continuous_iff Γ d).mpr
    simpa only [Function.comp_def, ← hdiff] using actual_positive_expression_continuous Γ u hu.1
  have hDcont : Continuous D := by
    let f := (axialFermiChart (γ : SL(2, ℝ)) hγ).symm
    have he : D = d ∘ OrbitSurface.projection Γ ∘ f := by
      funext p
      have hp : f p = A • fermiPoint p.1 (s*p.2) := by
        let F := axialFermiChart (γ : SL(2, ℝ)) hγ
        apply F.injective
        change F (F.symm p) = F (A • fermiPoint p.1 (s*p.2))
        rw [F.apply_symm_apply]
        exact (axialFermiChart_frame (γ : SL(2, ℝ)) hγ p).symm
      simp only [Function.comp_apply, hp]
      rfl
    rw [he]
    exact hDc.comp ((OrbitSurface.continuous_projection Γ).comp f.continuous)
  obtain ⟨hS, hInt⟩ := actual_fermi_tail_squared_norm_parseval_integrable Γ u hu.2 γ hγ a hinj hv.continuous
  obtain ⟨hD, hIntD⟩ := actual_fermi_tail_squared_norm_parseval_integrable Γ d hd γ hγ a hinj hDcont
  have hPDE (m : ℤ) (r : ℝ) : deriv (deriv (bₘ m)) r = q m r • bₘ m r - dₘ m r := by
    have hh := actual_surface_residual_mode Γ u hu d hdiff γ hγ (1/2) m r
    dsimp only at hh
    simp only [show (1/4-(1/2)^2 : ℝ) = 0 by norm_num, zero_smul, sub_zero] at hh
    change dₘ m r = -deriv (deriv (bₘ m)) r + q m r • bₘ m r at hh
    rw [hh]
    abel
  have hLocal (m : ℤ) : E m ≤ C * U m + L m := by
    have hLoc := radial_graph_derivative_cutoff_estimate (bₘ m) (dₘ m) (q m) ζ
      (conjugated_mode_contDiff_two s hs v hv m)
      ((continuous_const.mul Real.continuous_cosh).sqrt.smul
        (continuous_actualCoefficientIntegral D hDcont m))
      (hQc m)
      hζ a b K hab hζa hζb hζbound hDζbound (fun r _ => by dsimp only [q]; positivity)
      (fun r _ => hPDE m r)
    dsimp only [E]
    refine hLoc.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ hC) ?_)
    · dsimp only [U]
      rw [intervalIntegral.integral_of_le hab]
      exact integral_mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
        (Eventually.of_forall fun _ => sq_nonneg _) (hInt m)
    · dsimp only [L]
      rw [intervalIntegral.integral_of_le hab]
      exact integral_mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
        (Eventually.of_forall fun _ => sq_nonneg _) (hIntD m)
  have hA : HasSum U (∫ z in T, ‖u z‖^2 ∂OrbitSurface.area Γ) := hS
  have hB : HasSum L (∫ z in T, ‖d z‖^2 ∂OrbitSurface.area Γ) := hD
  have hN (m : ℤ) : 0 ≤ E m := intervalIntegral.integral_nonneg hab (fun _ _ => by positivity)
  have hBound (B : Finset ℤ) : ∑ m ∈ B, E m ≤
      C * (∫ z, ‖u z‖^2 ∂OrbitSurface.area Γ) + ∫ z, ‖d z‖^2 ∂OrbitSurface.area Γ := by
    have hU := hA.tsum_eq ▸ hA.summable.sum_le_tsum B (fun m _ => integral_nonneg (fun _ => sq_nonneg _))
    have hL := hB.tsum_eq ▸ hB.summable.sum_le_tsum B (fun m _ => integral_nonneg (fun _ => sq_nonneg _))
    have huI := (memLp_two_iff_integrable_sq_norm hu.2.aestronglyMeasurable).mp hu.2
    have hdI := (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hd
    have hUbound := hU.trans (setIntegral_le_integral huI (Eventually.of_forall fun _ => sq_nonneg _))
    have hLbound := hL.trans (setIntegral_le_integral hdI (Eventually.of_forall fun _ => sq_nonneg _))
    calc
      _ ≤ ∑ m ∈ B, (C * U m + L m) := Finset.sum_le_sum (fun m _ => hLocal m)
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_left hUbound hC) hLbound
  exact ⟨summable_of_sum_le hN hBound, Real.tsum_le_of_sum_le hN hBound⟩

end WP.V5.Spectral.FunnelModes
