import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ParametricOutgoingMode
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.AnalyticPartialResolvent
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.InitialResolvent
import Papers.WP.Proof.Spectral.ActualLaplacian.ActualAdjointEigenRepresentative

/-! The original resolvent of a smooth forcing has the literal single
outgoing zeroth mode above the forcing in every original cusp. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane ContDiff

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving
open ActualOperator PartialSpectral WP.V5.Spectral.FunnelModes WP.V5.Stage1.FermiCollar

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

/-- The coefficients of the original right resolvent above a smooth
compact source have no incoming term, simultaneously in all native cusps. -/
theorem original_compact_forced_resolvent_has_outgoing_modes
    (hG : GraphSingleValued (closedDifferentialGraph Γ))
    (g : ActualPDE.Surface Γ → ℂ) (hg : ActualPDE.IsSmoothSquareIntegrable Γ g)
    (s : ℂ) (hs : 1/2 < s.re) (hIm : s.im ≠ 0) (Y : ℝ) (hY : 0 < Y)
    (hOut : ∀ i : Fin C.count, ∀ r : ℝ, 0 < r → ∀ t : ℝ,
      g (OrbitSurface.projection Γ (C.scaling i • logarithmicCuspPoint Y hY (r,t))) = 0)
    (hInj : ∀ i : Fin C.count, InjOn (OrbitSurface.projection Γ)
      ((fun z : ℍ => C.scaling i • z) '' horoballStrip 1 Y)) :
    ∃ (u : ActualPDE.Surface Γ → ℂ) (B : Fin C.count → ℂ),
      ActualPDE.IsSmoothSquareIntegrable Γ u ∧
      u =ᵐ[ActualPDE.surfaceArea Γ]
        (partialResolvent (laplacian Γ hG) (s*(1-s)) (hg.2.toLp g) : ActualPDE.Surface Γ → ℂ) ∧
      (∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z =
        (s*(1-s))*u (OrbitSurface.projection Γ z) + g (OrbitSurface.projection Γ z)) ∧
      ∀ i : Fin C.count, ∀ r : ℝ, 0 < r →
        actualRadialCoefficient (actualLogCuspPullback Γ u (C.scaling i) Y hY) 0 r =
          B i*Complex.exp ((1-s)*(r : ℂ)) := by
  classical
  let A := laplacian Γ hG
  let z := s*(1-s)
  let v := partialResolvent A z (hg.2.toLp g)
  have hZim : z.im = (1-2*s.re)*s.im := by
    simp only [z,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,zero_sub]
    ring
  have hR : IsResolventAt A z := actual_laplacian_has_nonreal_resolvent Γ hG z
    (hZim ▸ mul_ne_zero (by linarith) hIm)
  obtain ⟨hDom,hVal⟩ := partialResolvent_right A z hR (hg.2.toLp g)
  have hPair : (v,z • v + hg.2.toLp g) ∈ A.graph := by
    refine A.mem_graph_iff.mpr ⟨⟨v,hDom⟩,rfl,?_⟩
    simpa only [add_comm] using sub_eq_iff_eq_add.mp hVal
  let T := minimalLaplacian Γ (compactCoreGraph_singleValued Γ)
  have hTa : A = T.adjoint := laplacian_eq_maximal Γ (compactCoreGraph_singleValued Γ) hG
  have hTg : T.graph = compactCoreGraph Γ := operatorFromGraph_graph _ _
  have hTd : Dense (T.domain : Set (ActualOperator.H Γ)) := compactCoreGraph_dense Γ
  have hPair' : (v,z • v + hg.2.toLp g) ∈ (compactCoreGraph Γ).adjoint := by
    rw [hTa,LinearPMap.adjoint_graph_eq_graph_adjoint hTd,hTg] at hPair
    exact hPair
  have hgMeas : Measurable g := (continuous_of_zeroExtendedLift_continuousOn Γ hg.1.continuousOn).measurable
  obtain ⟨u,hu,hUV,hAu⟩ := actual_adjoint_forced_vector_has_smooth_section_complex Γ v z g hg hgMeas hPair'
  obtain hMode := fun i : Fin C.count => actual_l2_cusp_outgoing_of_homogeneous_tail Γ C
    u i s hs Y hY (hu.1.of_le (by simp))
    (fun r hr t => by
      dsimp only
      rw [hUV, hOut i r hr t,add_zero]) hu.2 (hInj i)
  choose B hB using hMode
  exact ⟨u,B,hu,hAu,hUV,hB⟩

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
