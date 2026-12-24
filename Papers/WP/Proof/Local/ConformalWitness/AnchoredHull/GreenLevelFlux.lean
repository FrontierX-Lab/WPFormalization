import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenLevelLength
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The Cauchy--Schwarz step in (X.7) on the physical level-set measure. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

open Set Filter MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

private theorem measure_square_le_integral_weight_mul_inverse
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (w : X → ℝ) (hw : ∀ᵐ x ∂μ, 0 < w x)
    (hW : Integrable w μ) (hInv : Integrable (fun x => (w x)⁻¹) μ) :
    (μ Set.univ).toReal^2 ≤ (∫ x, w x ∂μ) * (∫ x, (w x)⁻¹ ∂μ) := by
  let a (x : X) := Real.sqrt (w x)
  let b (x : X) := Real.sqrt (w x)⁻¹
  have ha (x : X) : 0 ≤ a x := Real.sqrt_nonneg _
  have hb (x : X) : 0 ≤ b x := Real.sqrt_nonneg _
  have hPowerA : (fun x => ‖a x‖^2) =ᵐ[μ] w := by
    filter_upwards [hw] with x hx
    rw [Real.norm_of_nonneg (ha x)]
    exact Real.sq_sqrt hx.le
  have hPowerB : (fun x => ‖b x‖^2) =ᵐ[μ] fun x => (w x)⁻¹ := by
    filter_upwards [hw] with x hx
    rw [Real.norm_of_nonneg (hb x)]
    exact Real.sq_sqrt (inv_nonneg.mpr hx.le)
  have hA : MemLp a 2 μ :=
    (memLp_two_iff_integrable_sq_norm (Real.continuous_sqrt.comp_aestronglyMeasurable
      hW.aestronglyMeasurable)).mpr (hW.congr hPowerA.symm)
  have hB : MemLp b 2 μ :=
    (memLp_two_iff_integrable_sq_norm (Real.continuous_sqrt.comp_aestronglyMeasurable
      hInv.aestronglyMeasurable)).mpr (hInv.congr hPowerB.symm)
  have hLeft : (∫ x, a x * b x ∂μ) = (μ Set.univ).toReal := by
    calc
      _ = ∫ _x, (1 : ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hw] with x hx
        change Real.sqrt (w x) * Real.sqrt (w x)⁻¹ = 1
        rw [← Real.sqrt_mul hx.le, mul_inv_cancel₀ hx.ne', Real.sqrt_one]
      _ = _ := by simp [measureReal_def]
  have hIntA : (∫ x, a x ^ (2 : ℝ) ∂μ) = ∫ x, w x ∂μ := by
    apply integral_congr_ae
    filter_upwards [hPowerA] with x hx
    rw [Real.rpow_two, ← Real.norm_of_nonneg (ha x)]
    exact hx
  have hIntB : (∫ x, b x ^ (2 : ℝ) ∂μ) = ∫ x, (w x)⁻¹ ∂μ := by
    apply integral_congr_ae
    filter_upwards [hPowerB] with x hx
    rw [Real.rpow_two, ← Real.norm_of_nonneg (hb x)]
    exact hx
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (Eventually.of_forall ha) (Eventually.of_forall hb)
    (by simpa using hA) (by simpa using hB)
  rw [hLeft, hIntA, hIntB, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hCS
  have hAP : 0 ≤ ∫ x, w x ∂μ := integral_nonneg_of_ae (hw.mono fun _ h => h.le)
  have hBP : 0 ≤ ∫ x, (w x)⁻¹ ∂μ := integral_nonneg_of_ae (hw.mono fun _ h => inv_nonneg.mpr h.le)
  calc
    (μ Set.univ).toReal^2 ≤ (Real.sqrt (∫ x, w x ∂μ) * Real.sqrt (∫ x, (w x)⁻¹ ∂μ))^2 :=
      (sq_le_sq₀ ENNReal.toReal_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr hCS
    _ = _ := by rw [mul_pow, Real.sq_sqrt hAP, Real.sq_sqrt hBP]

/-- The inverse-gradient boundary integral on the original positive
regular level dominates the square of its actual perimeter when the
ordinary Green unit-source flux equals one. -/
theorem actual_green_regular_level_inverse_gradient_bound
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (hCompact : IsCompact (closure U))
    (o : OrbitSurface Γ) (ho : o ∈ U)
    (u : OrbitSurface Γ → ℝ) (hCont : ContinuousOn u (closure U \ {o}))
    (hBoundary : ∀ q ∈ frontier U, u q = 0) (hPole : Tendsto u (𝓝[≠] o) atTop)
    (hHarmonic : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ u) (z : ℂ))
    (t : ℝ) (ht : 0 < t) (hReg : GreenRegularLevel Γ U o u t) :
    let T := frontier (positiveGreenSuperlevel U o u t)
    let H := (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ))
    let w := greenGradientNorm Γ U o u hHarmonic
    (∫ q in T, w q ∂H) = 1 →
      (H T).toReal^2 ≤ ∫ q in T, (w q)⁻¹ ∂H := by
  dsimp only
  intro hFlux
  let D := positiveGreenSuperlevel U o u t
  let T := frontier D
  let H := (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ))
  let w := greenGradientNorm Γ U o u hHarmonic
  have hEq : T = {q ∈ U \ {o} | u q = t} :=
    actual_green_regular_level_eq_frontier Γ U hU o ho u hCont hBoundary hPole t ht hReg
  have hSub : T ⊆ U \ {o} := fun q hq => ((hEq ▸ hq) : q ∈ {q ∈ U \ {o} | u q = t}).1
  have htK : IsCompact T := hCompact.of_isClosed_subset isClosed_frontier
    (frontier_subset_closure.trans (closure_mono fun _ hq => hq.1))
  have htM : MeasurableSet T := isClosed_frontier.measurableSet
  have hP (q : OrbitSurface Γ) (hq : q ∈ T) : 0 < w q :=
    greenGradientNorm_pos_on_regular Γ U o u hHarmonic t hReg q (hSub hq)
      ((hEq ▸ hq) : q ∈ {q ∈ U \ {o} | u q = t}).2
  have hW : ContinuousOn w T := (greenGradientNorm_continuousOn Γ U o u hHarmonic hU).mono hSub
  have hInv : ContinuousOn (fun p => (w p)⁻¹) T :=
    hW.inv₀ fun p hp => (hP p hp).ne'
  change (∫ q in T, w q ∂H) = 1 at hFlux
  have hFinite : H T ≠ ⊤ := (actual_green_regular_level_hausdorff_lt_top Γ U hU hCompact
    o ho u hCont hBoundary hPole hHarmonic t ht hReg).ne
  have hWI : IntegrableOn w T H :=
    hW.integrableOn_of_subset_isCompact htK htM Subset.rfl hFinite
  have hII : IntegrableOn (fun p => (w p)⁻¹) T H :=
    hInv.integrableOn_of_subset_isCompact htK htM Subset.rfl hFinite
  have hPos : ∀ᵐ q ∂(H.restrict T), 0 < w q := (ae_restrict_mem htM).mono hP
  have hCS := measure_square_le_integral_weight_mul_inverse (H.restrict T) w hPos hWI hII
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter] at hCS
  change (H T).toReal^2 ≤ (∫ q in T, w q ∂H) * (∫ q in T, (w q)⁻¹ ∂H) at hCS
  rw [hFlux, one_mul] at hCS
  exact hCS

end WP.V5.Local.ConformalWitness.AnchoredHull
