import Papers.WP.Proof.Spectral.ActualLaplacian.NativeClosedLaplacianFacts
import Papers.WP.Proof.Spectral.OperatorFormCore.NonnegativeGraphShiftedInverse
import Papers.WP.Proof.Spectral.V5LaplacianClassicalBridges
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.CutoffResolventIdentities

/-! Approximation by the actual compact differential graph for the
localized comparison of the original surface resolvents. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

open Set InnerProductSpace
open scoped MatrixGroups UpperHalfPlane Topology

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Task2.CriticalMoving ActualOperator PartialSpectral

/-- The common real reference parameter is in the genuine resolvent set
of every original quotient, with the same norm bound at pinching. -/
theorem exists_actual_laplacian_shifted_contraction
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) :
    let A := laplacian Γ hG
    ∃ R : ActualOperator.H Γ →L[ℂ] ActualOperator.H Γ, ‖R‖ ≤ 1 ∧ R.adjoint = R ∧
      (∀ y, ∃ h : R y ∈ A.domain, A ⟨R y,h⟩ + R y = y) ∧
      ∀ u : A.domain, R (A u + (u : ActualOperator.H Γ)) = (u : ActualOperator.H Γ) := by
  let A : ActualOperator.H Γ →ₗ.[ℂ] ActualOperator.H Γ := laplacian Γ hG
  have hPos := actual_laplacian_nonnegative Γ hG
  obtain ⟨R,hRight,hLeft,hAdj,_⟩ :=
    WP.V5.Spectral.OperatorFormCore.nonnegative_selfAdjoint_graph_shiftedInverse A
      (laplacian_selfAdjoint Γ hG) (laplacian_isClosed Γ hG) hPos
  refine ⟨R,?_,hAdj.adjoint_eq,hRight,hLeft⟩
  apply R.opNorm_le_bound (by norm_num)
  intro y
  have hInv' (x : ActualOperator.H Γ) : ∃ h : R x ∈ A.domain, A ⟨R x,h⟩ - ((-1 : ℝ) : ℂ) • R x = x := by
    obtain ⟨h,hEq⟩ := hRight x
    exact ⟨h,by simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_smul,one_smul,sub_neg_eq_add] using hEq⟩
  simpa only [neg_neg,div_one,one_mul] using
    negative_resolvent_apply_bound A hPos (-1) (by norm_num) R hInv' y

/-- Each genuine resolvent solution can be approximated in value and
residual by the specified compactly supported differential graph. -/
theorem actual_resolvent_compact_graph_approximation
    (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (z : ℂ)
    (R : ActualOperator.H Γ →L[ℂ] ActualOperator.H Γ)
    (hRight : ∀ f : ActualOperator.H Γ, ∃ h : R f ∈ (laplacian Γ hG).domain,
      (laplacian Γ hG) ⟨R f,h⟩ - z • R f = f)
    (f : ActualOperator.H Γ) (ε : ℝ) (hε : 0 < ε) :
    ∃ p ∈ compactCoreGraph Γ, ‖p.1 - R f‖ < ε ∧ ‖p.2 - z • p.1 - f‖ < ε := by
  obtain ⟨hDom,hEq⟩ := hRight f
  let u : (laplacian Γ hG).domain := ⟨R f,hDom⟩
  let H₀ := ActualOperator.H Γ
  let p : H₀ × H₀ := (R f, laplacian Γ hG u)
  let U : Set (H₀ × H₀) := {q | ‖q.1 - R f‖ < ε ∧ ‖q.2 - z • q.1 - f‖ < ε}
  have hValue : Continuous (fun q : H₀ × H₀ => ‖q.1 - R f‖) :=
    (continuous_fst.sub continuous_const).norm
  have hSMul : Continuous (fun q : H₀ × H₀ => z • q.1) :=
    (continuous_const_smul z).comp continuous_fst
  have hShift : Continuous (fun q : H₀ × H₀ => q.2 - z • q.1) :=
    continuous_snd.sub hSMul
  have hResidual : Continuous (fun q : H₀ × H₀ => ‖q.2 - z • q.1 - f‖) :=
    (hShift.sub continuous_const).norm
  have hU : IsOpen U :=
    (isOpen_lt hValue continuous_const).inter (isOpen_lt hResidual continuous_const)
  have hp : p ∈ U := by
    change laplacian Γ hG u - z • R f = f at hEq
    change ‖R f - R f‖ < ε ∧ ‖laplacian Γ hG u - z • R f - f‖ < ε
    simpa only [sub_self,norm_zero,hEq] using And.intro hε hε
  have hGraph : p ∈ (laplacian Γ hG).graph := (laplacian Γ hG).mem_graph u
  rw [laplacian_graph Γ hG] at hGraph
  have hCl : p ∈ closure (compactCoreGraph Γ : Set (ActualOperator.H Γ × ActualOperator.H Γ)) := hGraph
  obtain ⟨q,hq,hCore⟩ := mem_closure_iff.mp hCl U hU hp
  exact ⟨q,hCore,hq⟩

end WP.V5.Spectral.SchulzeExact
