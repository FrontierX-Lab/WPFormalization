import Papers.WP.Proof.Spectral.EisensteinConstantTerm.IncomingCuspForce
import Papers.WP.Proof.Spectral.ActualLaplacian.EigenfunctionCompactTesting
import Papers.WP.Proof.Spectral.V5LaplacianClassicalBridges
import Papers.WP.Proof.Spectral.OperatorFormCore.NonnegativeSpectrum

/-! The square-integrable initial remainder is precisely the actual closed
Laplacian resolvent of the literal compact cusp forcing. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff MatrixGroups UpperHalfPlane

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving WP.V5.Spectral.OperatorFormCore
open WP.V5.Stage1.RegularizedHeat.SourceProposal PartialSpectral ActualOperator

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

/-- In the original partial operator, every smooth L² function with an L²
actual positive Laplacian belongs to the closed graph with that companion. -/
theorem actual_smooth_pair_mem_closed_laplacian_graph
    (hG : GraphSingleValued (closedDifferentialGraph Γ))
    (u v : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (hv : MemLp v 2 (ActualPDE.surfaceArea Γ))
    (hP : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z = v (OrbitSurface.projection Γ z)) :
    (hu.2.toLp u,hv.toLp v) ∈ (laplacian Γ hG).graph := by
  let h0 := compactCoreGraph_singleValued Γ
  let T := minimalLaplacian Γ h0
  have hTA : laplacian Γ hG = T.adjoint := laplacian_eq_maximal Γ h0 hG
  have hTg : T.graph = compactCoreGraph Γ := operatorFromGraph_graph _ h0
  have hTd : Dense (T.domain : Set (ActualOperator.H Γ)) := compactCoreGraph_dense Γ
  rw [hTA,LinearPMap.adjoint_graph_eq_graph_adjoint hTd,hTg,Submodule.mem_adjoint_iff]
  intro x y h
  exact sub_eq_zero.mpr (compact_test_smooth_pair Γ u v hu hv hP (x,y) h)

/-- A nonreal spectral parameter belongs to the resolvent set of the
original closed quotient Laplacian. -/
theorem actual_laplacian_has_nonreal_resolvent
    (hG : GraphSingleValued (closedDifferentialGraph Γ))
    (eigenvalue : ℂ) (hIm : eigenvalue.im ≠ 0) : IsResolventAt (laplacian Γ hG) eigenvalue := by
  let A := laplacian Γ hG
  have hA := laplacian_selfAdjoint Γ hG
  have hC := laplacian_isClosed Γ hG
  have hP := laplacian_nonnegative Γ hG
  obtain ⟨R,hRight,hLeft,hR,_⟩ := nonnegative_selfAdjoint_graph_shiftedInverse A hA hC hP
  have hRRight (y : ActualOperator.H Γ) : ∃ hy : R y ∈ A.domain, A ⟨R y,hy⟩ - (-1:ℂ) • R y = y := by
    simpa only [neg_one_smul,sub_neg_eq_add] using hRight y
  have hRLeft (x : A.domain) : R (A x - (-1:ℂ) • (x : ActualOperator.H Γ)) = (x : ActualOperator.H Γ) := by
    simpa only [neg_one_smul,sub_neg_eq_add] using hLeft x
  let z := (eigenvalue+1)⁻¹
  have hAdd : eigenvalue+1 ≠ 0 := by
    intro h
    exact hIm (by simpa [Complex.add_im] using congrArg Complex.im h)
  have hz : z ≠ 0 := inv_ne_zero hAdd
  have hSpec : z ∉ spectrum ℂ R := by
    intro h
    have hRe := SpectrumRestricts.rightInvOn hR.spectrumRestricts h
    have hZ : z.im = 0 := by
      change (z.re : ℂ) = z at hRe
      simpa only [Complex.ofReal_im] using (congrArg Complex.im hRe).symm
    have hZ' : -(eigenvalue.im) / (eigenvalue+1).normSq = 0 := by
      simpa only [z,Complex.inv_im,Complex.add_im,Complex.one_im,add_zero] using hZ
    exact hIm (neg_eq_zero.mp ((div_eq_zero_iff.mp hZ').resolve_right (fun h => hAdd (Complex.normSq_eq_zero.mp h))))
  have hRes := bounded_resolvent_inverse_shift_of_notMem_spectrum A (-1) z hz R hRRight hRLeft hSpec
  convert hRes using 1
  dsimp [z]
  rw [inv_inv]
  ring

/-- The actual spectral parameter of a point in the initial half-plane
lies in the resolvent set of the original closed graph. -/
theorem initial_eisenstein_parameter_resolvent
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (s : ℂ) (hs : 1 < s.re) :
    IsResolventAt (laplacian Γ hG) (s*(1-s)) := by
  let A := laplacian Γ hG
  let eigenvalue := s*(1-s)
  have hA := laplacian_selfAdjoint Γ hG
  have hC := laplacian_isClosed Γ hG
  have hP := laplacian_nonnegative Γ hG
  by_cases hsI : s.im = 0
  · have hEq : (↑(s.re*(1-s.re)) : ℂ) = eigenvalue := by
      apply Complex.ext <;> simp [eigenvalue,Complex.mul_re,Complex.mul_im,hsI]
    have hNeg : s.re*(1-s.re) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have hN : (s.re*(1-s.re)) ∉ realSpectrum A := by
      intro h
      exact (not_le_of_gt hNeg) (nonnegative_selfAdjoint_realSpectrum_subset A hA hC hP h)
    change ¬ ¬ IsResolventAt A (↑(s.re*(1-s.re)) : ℂ) at hN
    rw [hEq] at hN
    exact not_not.mp hN
  · have hIm : eigenvalue.im ≠ 0 := by
      have hEq : eigenvalue.im = (1-2*s.re)*s.im := by
        simp only [eigenvalue,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,zero_sub]
        ring
      rw [hEq]
      exact mul_ne_zero (by linarith) hsI
    exact actual_laplacian_has_nonreal_resolvent Γ hG eigenvalue hIm

/-- The original initial Eisenstein wave is its prescribed cutoff incoming
wave minus the genuine closed Laplacian resolvent of the exact compact defect. -/
theorem original_initial_eisenstein_resolvent_identity
    (hG : GraphSingleValued (closedDifferentialGraph Γ))
    (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ) (hE : EisensteinIdentification Γ C E)
    (hArea : ActualPDE.surfaceArea Γ univ ≠ ⊤) (j : Fin C.count) (s : ℂ) (hs : 1 < s.re)
    {T : ℝ} (hT : C.height j < T) :
    let A := laplacian Γ hG
    let eigenvalue := s*(1-s)
    let b := originalIncomingCuspWave Γ C j s T
    ∃ (F : ActualPDE.Surface Γ → ℂ) (hF : MemLp F 2 (ActualPDE.surfaceArea Γ))
      (hW : MemLp (E j s-b) 2 (ActualPDE.surfaceArea Γ))
      (R : ActualOperator.H Γ →L[ℂ] ActualOperator.H Γ),
      Continuous F ∧ tsupport F ⊆ originalCuspTransitionBand Γ C j T ∧
      (∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ b z - eigenvalue*b (OrbitSurface.projection Γ z) =
        F (OrbitSurface.projection Γ z)) ∧
      (∀ y : ActualOperator.H Γ, ∃ hy : R y ∈ A.domain, A ⟨R y,hy⟩ - eigenvalue • R y = y) ∧
      (∀ x : A.domain, R (A x - eigenvalue • (x : ActualOperator.H Γ)) = (x : ActualOperator.H Γ)) ∧
      hW.toLp (E j s-b) = -(R (hF.toLp F)) := by
  dsimp only
  let A := laplacian Γ hG
  let eigenvalue := s*(1-s)
  let b := originalIncomingCuspWave Γ C j s T
  let U := E j s-b
  obtain ⟨F,hFC,hF,hFS,hForce⟩ := exists_original_incoming_cusp_compact_force Γ C j s hs hT
  obtain ⟨R,hRight,hLeft⟩ := initial_eisenstein_parameter_resolvent Γ hG s hs
  have hW := initial_eisenstein_minus_incoming_memLp Γ C E hE hArea j s hs hT
  have hB := original_incoming_cusp_wave_smooth Γ C j s hT
  have hEeq := original_initial_eisenstein_smooth_eigenfunction Γ C E hE j s hs
  have hLift : ActualPDE.zeroExtendedLift Γ U =
      ActualPDE.zeroExtendedLift Γ (E j s) - ActualPDE.zeroExtendedLift Γ b := by
    funext z
    by_cases hz : 0 < z.im <;> simp [U,ActualPDE.zeroExtendedLift,hz]
  have hU : ActualPDE.IsSmoothSquareIntegrable Γ U := by
    refine ⟨?_,hW⟩
    rw [hLift]
    exact hEeq.1.sub hB
  let V : ActualPDE.Surface Γ → ℂ := eigenvalue • U - F
  have hV : MemLp V 2 (ActualPDE.surfaceArea Γ) := (hW.const_smul eigenvalue).sub hF
  have hUV (z : ℍ) : ActualPDE.positiveHyperbolicExpression Γ U z = V (OrbitSurface.projection Γ z) := by
    have hZ : (z : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet := z.im_pos
    have hN := UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hZ
    have hE2 : ContDiffAt ℝ 2 (ActualPDE.zeroExtendedLift Γ (E j s)) (z : ℂ) :=
      ((hEeq.1 z hZ).contDiffAt hN).of_le (by simp)
    have hB2 : ContDiffAt ℝ 2 (ActualPDE.zeroExtendedLift Γ b) (z : ℂ) :=
      ((hB z hZ).contDiffAt hN).of_le (by simp)
    have hAdd : ActualPDE.positiveHyperbolicExpression Γ U z =
        ActualPDE.positiveHyperbolicExpression Γ (E j s) z -
          ActualPDE.positiveHyperbolicExpression Γ b z := by
      simp only [ActualPDE.positiveHyperbolicExpression,hLift,hE2.laplacian_sub hB2,mul_sub]
    have h₁ := hEeq.2 z
    have h₂ := hForce z
    rw [hAdd,h₁]
    change _ = eigenvalue * (E j s (OrbitSurface.projection Γ z) - b (OrbitSurface.projection Γ z)) - F (OrbitSurface.projection Γ z)
    change ActualPDE.positiveHyperbolicExpression Γ b z - eigenvalue*b (OrbitSurface.projection Γ z) =
      F (OrbitSurface.projection Γ z) at h₂
    rw [← h₂]
    ring
  have hPair := actual_smooth_pair_mem_closed_laplacian_graph Γ hG U V hU hV hUV
  change (hW.toLp U,hV.toLp V) ∈ A.graph at hPair
  obtain ⟨x,hx,hValue⟩ := A.mem_graph_iff.mp hPair
  have hX : (x : ActualOperator.H Γ) = hW.toLp U := hx
  have hOut : A x = eigenvalue • hW.toLp U - hF.toLp F := by
    rw [show A x = hV.toLp V from hValue]
    exact (MemLp.toLp_sub (hW.const_smul eigenvalue) hF).trans (by rw [MemLp.toLp_const_smul])
  have hEq := hLeft x
  change R (A x - eigenvalue • (x : ActualOperator.H Γ)) = (x : ActualOperator.H Γ) at hEq
  rw [hOut,hX,sub_sub_cancel_left,map_neg] at hEq
  exact ⟨F,hF,hW,R,hFC,hFS,hForce,hRight,hLeft,hEq.symm⟩

#print axioms actual_smooth_pair_mem_closed_laplacian_graph
#print axioms initial_eisenstein_parameter_resolvent
#print axioms original_initial_eisenstein_resolvent_identity

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
