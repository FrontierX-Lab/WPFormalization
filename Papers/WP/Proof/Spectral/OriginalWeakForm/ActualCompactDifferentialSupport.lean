import Papers.WP.Proof.Spectral.OriginalWeakForm.ActualGradientLocalBounds
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.QuotientGradientPeriodization
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.EuclideanGreen

/-! The compact support used to localize the original mixed Green identity
contains both the actual gradient and the actual differential expression. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set Metric InnerProductSpace
open scoped UpperHalfPlane MatrixGroups Topology ENNReal Laplacian

namespace WP.V5.Spectral.OriginalWeakForm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving ActualOperator

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem lift_eventually_zero_of_notMem_tsupport (v : ActualPDE.Surface Γ → ℂ) (z : ℍ)
    (hz : OrbitSurface.projection Γ z ∉ tsupport v) :
    ActualPDE.zeroExtendedLift Γ v =ᶠ[𝓝 (z : ℂ)] (fun _ => (0 : ℂ)) := by
  let B : Set ℍ := OrbitSurface.projection Γ ⁻¹' (tsupport v)ᶜ
  have hB : IsOpen B := isClosed_tsupport v |>.isOpen_compl.preimage
    (OrbitSurface.continuous_projection Γ)
  have hOpen : IsOpen (((↑) : ℍ → ℂ) '' B) :=
    UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hB
  filter_upwards [hOpen.mem_nhds ⟨z,hz,rfl⟩] with w hw
  obtain ⟨x,hx,rfl⟩ := hw
  rw [zeroExtendedLift_coe]
  exact image_eq_zero_of_notMem_tsupport hx

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Both real coordinate derivatives of a compactly supported quotient test
vanish outside that same closed support. -/
theorem normalizedLiftGradient_eq_zero_of_notMem_tsupport (v : ActualPDE.Surface Γ → ℂ) (z : ℍ)
    (hz : OrbitSurface.projection Γ z ∉ tsupport v) : normalizedLiftGradient Γ v z = 0 := by
  have hf : fderiv ℝ (ActualPDE.zeroExtendedLift Γ v) (z : ℂ) =
      fderiv ℝ (Function.const ℂ (0 : ℂ)) (z : ℂ) :=
    (lift_eventually_zero_of_notMem_tsupport Γ v z hz).fderiv_eq
  rw [fderiv_const] at hf
  unfold normalizedLiftGradient
  rw [hf]
  ext i
  fin_cases i <;> simp

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The genuine positive differential expression has no additional support. -/
theorem positiveHyperbolicExpression_eq_zero_of_notMem_tsupport (v : ActualPDE.Surface Γ → ℂ) (z : ℍ)
    (hz : OrbitSurface.projection Γ z ∉ tsupport v) :
    ActualPDE.positiveHyperbolicExpression Γ v z = 0 := by
  change -((z.im ^ 2 : ℝ) : ℂ) * Δ (ActualPDE.zeroExtendedLift Γ v) (z : ℂ) = 0
  rw [(laplacian_congr_nhds (lift_eventually_zero_of_notMem_tsupport Γ v z hz)).eq_of_nhds]
  simp

end WP.V5.Spectral.OriginalWeakForm
