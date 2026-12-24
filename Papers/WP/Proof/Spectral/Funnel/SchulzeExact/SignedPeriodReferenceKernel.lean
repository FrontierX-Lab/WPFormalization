import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCyclicKernelReferenceContinuation
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralPinchingPhysicalKernel

/-! Identifying the original compact graph factor in the fixed signed
period retains the same factor throughout the initial and complex rays. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory InnerProductSpace
open scoped MatrixGroups UpperHalfPlane InnerProductSpace

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.ActualOperator WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Spectral.ModelZeta

/-- At the actual cusp opening the exact signed-plane kernel vanishes
on the inactive half-cell. -/
theorem zero_literal_pinching_cutoff_kernel_inactive
    (z : ℂ) (A A₁ B : ℝ) (J κ₁ κ₂ : ℝ → ℝ) (x y : ℝ × ℝ) (hx : x.1 ≤ 0) :
    literalPinchingCutoffKernel z 0 A A₁ B J κ₁ κ₂ (x,y) = 0 := by
  by_cases h : y.1 ∈ Icc A A₁ ∧ x.1 ≤ B
  · simp only [literalPinchingCutoffKernel,literalPinchingBandRows,if_pos h,
      pinchingSeparatedGreenRow,pinchingSeparatedNormalRow,if_neg (not_lt_of_ge hx),
      lt_irrefl,false_and,and_false,ite_false,mul_zero,add_zero]
  · simp only [literalPinchingCutoffKernel,literalPinchingBandRows,if_neg h,mul_zero,add_zero]

/-- The exact model factor tested on the actual original compact graph
is its fixed signed-period complex Green factor everywhere. -/
theorem actual_cyclic_reference_factor_into_fixed_period
    {E X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (H : Subgroup SL(2, ℝ)) [DiscreteTopology H] [IsCancelSMul H ℍ]
    (g : SL(2, ℝ)) (hH : H = Subgroup.zpowers g)
    (hG : GraphSingleValued (closedDifferentialGraph H))
    (A : E →ₗ.[ℂ] E) (core : Submodule ℂ (E × E))
    (hCore : (A.graph : Set (E × E)) = closure (core : Set (E × E)))
    (R : E →L[ℂ] E) (J : ActualPDE.L2Space H →L[ℂ] ActualPDE.L2Space H)
    (D : E →L[ℂ] ActualPDE.L2Space H) (V : E →L[ℂ] X)
    (S : ActualPDE.L2Space H →ₗᵢ[ℂ] Y) (K : ℂ → X →L[ℂ] Y)
    (hK : AnalyticOnNhd ℂ K (rightHalfPlane (1/2)))
    (hRecover : ∀ z ∈ rightHalfPlane (1/2), ∀ f : X,
      S (S.toContinuousLinearMap.adjoint (K z f)) = K z f)
    (hR : ∀ f : E, ∃ hf : R f ∈ A.domain, A ⟨R f,hf⟩ - (-1 : ℂ) • R f = f)
    (hTest : ∀ (r : ℝ), 1 < r → ∀ p ∈ core,
      S (J (partialResolvent (laplacian H hG) ((r : ℂ) * (1 - (r : ℂ)))
        (D (p.2 - (-1 : ℂ) • p.1)))) = K (r : ℂ) (V p.1)) :
    ∀ z ∈ rightHalfPlane (1/2), S.toContinuousLinearMap.comp
      (J.comp ((partialResolvent (laplacian H hG) (z * (1 - z))).comp D)) =
      (K z).comp (V.comp R) := by
  let L : (X →L[ℂ] Y) →L[ℂ] (X →L[ℂ] ActualPDE.L2Space H) :=
    ContinuousLinearMap.compL ℂ X Y (ActualPDE.L2Space H) S.toContinuousLinearMap.adjoint
  let F (z : ℂ) := L (K z)
  have hF : AnalyticOnNhd ℂ F (rightHalfPlane (1/2)) :=
    fun z hz => (L.analyticAt (K z)).comp (hK z hz)
  have hSI (x : ActualPDE.L2Space H) : S.toContinuousLinearMap.adjoint (S x) = x := by
    have h := congrArg (fun A : ActualPDE.L2Space H →L[ℂ] ActualPDE.L2Space H => A x) S.adjoint_comp_self
    exact h
  have hInitial (r : ℝ) (hr : 1 < r) (p : E × E) (hp : p ∈ core) :
      J (partialResolvent (laplacian H hG) ((r : ℂ) * (1 - (r : ℂ)))
        (D (p.2 - (-1 : ℂ) • p.1))) = F (r : ℂ) (V p.1) := by
    have h := congrArg (fun y : Y => S.toContinuousLinearMap.adjoint y) (hTest r hr p hp)
    rw [hSI] at h
    exact h
  intro z hz
  have h := actual_cyclic_kernel_reference_factor_continuation H g hH hG A core hCore R J D V
    F hF hR hInitial z hz
  rw [h]
  apply ContinuousLinearMap.ext
  intro f
  exact hRecover z hz (V (R f))

end WP.V5.Spectral.SchulzeExact
