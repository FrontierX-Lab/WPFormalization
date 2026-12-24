import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCyclicModelResolvent
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.SeparatedEndCompactKernelFactor
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ContinuousWeakHolomorphic

/-! The original compact-band factor, identified on the physical
initial Green row, is the same original reference factor on the
complete spectral half-plane. -/

noncomputable section
set_option autoImplicit false

open Set Filter
open scoped MatrixGroups UpperHalfPlane InnerProductSpace

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.ActualOperator WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Spectral.ModelZeta

/-- The exact reference factor at every non-pole and pole parameter is
obtained by extending its original initial compact graph pairing. -/
theorem actual_cyclic_kernel_reference_factor_continuation
    {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (H : Subgroup SL(2,ℝ)) [DiscreteTopology H] [IsCancelSMul H ℍ]
    (g : SL(2,ℝ)) (hH : H = Subgroup.zpowers g)
    (hG : GraphSingleValued (closedDifferentialGraph H))
    (A : E →ₗ.[ℂ] E) (core : Submodule ℂ (E × E))
    (hCore : (A.graph : Set (E × E)) = closure (core : Set (E × E)))
    (R : E →L[ℂ] E) (J : ActualPDE.L2Space H →L[ℂ] ActualPDE.L2Space H)
    (D : E →L[ℂ] ActualPDE.L2Space H) (V : E →L[ℂ] X)
    (K : ℂ → X →L[ℂ] ActualPDE.L2Space H)
    (hK : AnalyticOnNhd ℂ K (rightHalfPlane (1/2)))
    (hR : ∀ f : E, ∃ hf : R f ∈ A.domain, A ⟨R f,hf⟩ - (-1 : ℂ) • R f = f)
    (hTest : ∀ (r : ℝ), 1 < r → ∀ p ∈ core,
      J (partialResolvent (laplacian H hG) ((r : ℂ) * (1 - (r : ℂ)))
        (D (p.2 - (-1 : ℂ) • p.1))) = K (r : ℂ) (V p.1)) :
    ∀ z ∈ rightHalfPlane (1/2), J.comp
      ((partialResolvent (laplacian H hG) (z * (1 - z))).comp D) = (K z).comp (V.comp R) := by
  let S (z : ℂ) := partialResolvent (laplacian H hG) (z * (1 - z))
  have hS : AnalyticOnNhd ℂ S (rightHalfPlane (1/2)) :=
    actual_cyclic_model_resolvent_analyticOnNhd H g hH hG
  intro z hz
  apply ContinuousLinearMap.ext
  intro f
  let L (z : ℂ) := J (S z (D f))
  let M (z : ℂ) := K z (V (R f))
  have hL : AnalyticOnNhd ℂ L (rightHalfPlane (1/2)) := by
    intro v hv
    let Q : (ActualPDE.L2Space H →L[ℂ] ActualPDE.L2Space H) →L[ℂ]
        ActualPDE.L2Space H := J.comp ((ContinuousLinearMap.apply ℂ _) (D f))
    exact (Q.analyticAt (S v)).comp (hS v hv)
  have hM : AnalyticOnNhd ℂ M (rightHalfPlane (1/2)) := by
    intro v hv
    let Q : (X →L[ℂ] ActualPDE.L2Space H) →L[ℂ] ActualPDE.L2Space H :=
      ContinuousLinearMap.apply ℂ _ (V (R f))
    exact (Q.analyticAt (K v)).comp (hK v hv)
  have hInit (r : ℝ) (hr : 1 < r) : L (r : ℂ) = M (r : ℂ) := by
    have hGraph : ∀ p ∈ core,
        J (S (r : ℂ) (D (p.2 - (-1 : ℂ) • p.1))) = K (r : ℂ) (V p.1) := hTest r hr
    have h := reference_defect_kernel_factor_of_compact_graph A core hCore (-1) R J
      (S (r : ℂ)) D V (K (r : ℂ)) hR hGraph
    exact congrArg (fun W : E →L[ℂ] ActualPDE.L2Space H => W f) h
  exact analytic_eqOn_right_halfPlane_of_initial L M hL hM hInit hz

end WP.V5.Spectral.SchulzeExact
