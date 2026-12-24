import Papers.WP.Proof.Spectral.OriginalRayleigh.Actual
import Papers.WP.Proof.Geometry.ActualCompleteFiniteType
import Papers.WP.Proof.Spectral.CriticalMatching.PartialEigenspaceOrthogonality

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.OriginalRayleigh
open WP.V5.Task2.CriticalMoving WP.Geometry.HyperbolicModel Set MeasureTheory
open WP.V5.Spectral.FunnelSmallSpectrumProof WP.V5.Stage1.CriticalMatching
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology
variable (Γ:Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
variable [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

/-- The literal finite-area constant has the original complete C-infinity
lift and original PDE eigenvalue ZERO. No zero-spectrum theorem is used. -/
lemma source_constant_one_pde : ActualPDE.IsEigenSection Γ 0 (fun _=>1) := by
  refine ⟨⟨?_,memLp_const (1:ℂ)⟩,?_⟩
  · have hc:ContDiffOn ℝ (⊤:ℕ∞) (fun _:ℂ=>(1:ℂ)) (ActualPDE.upperHalfPlaneSet):=contDiffOn_const
    apply hc.congr
    intro z hz
    change 0<z.im at hz
    unfold ActualPDE.zeroExtendedLift
    rw [dite_eq_left hz]
  · intro z
    have he:ActualPDE.zeroExtendedLift Γ (fun _=>1) =ᶠ[𝓝 (z:ℂ)] (fun _=>1) := by
      filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
      unfold ActualPDE.zeroExtendedLift
      rw [dite_eq_left hw]
    unfold ActualPDE.positiveHyperbolicExpression
    rw [(InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds]
    simp

/-- ONE actual constant vector in the same closed operator kernel, by the
exact approved FULL PDE carrier dictionary. No whole zero-eigenspace
classification or finite-spectrum input is consumed. -/
theorem source_oneL2_mem_eigenspace_zero :
    ActualOperator.oneL2 Γ∈PartialSpectral.eigenspace (ActualOperator.laplacian Γ hG) 0 := by
  change ActualOperator.oneL2 Γ∈(PartialSpectral.eigenspace (ActualOperator.laplacian Γ hG) 0:Set (ActualPDE.L2Space Γ))
  rw [ActualOperator.eigenspace_carrier_eq_pde Γ hG 0]
  exact ⟨(fun _=>1),source_constant_one_pde Γ,rfl⟩

theorem source_oneL2_ne_zero : ActualOperator.oneL2 Γ≠0 := by
  intro hz
  have hc:MemLp (fun _:ActualPDE.Surface Γ=>(1:ℂ)) 2 (ActualPDE.surfaceArea Γ):=memLp_const _
  have hz':hc.toLp (fun _=>1)=0:=hz
  have h0:(0:ActualPDE.L2Space Γ)=ᵐ[ActualPDE.surfaceArea Γ](fun _=>0):=Lp.coeFn_zero ℂ 2 (ActualPDE.surfaceArea Γ)
  have hfalse:∀ᵐp:ActualPDE.Surface Γ ∂ActualPDE.surfaceArea Γ,False := by
    filter_upwards [hc.coeFn_toLp,h0] with p hp hp0
    rw [hz'] at hp
    exact zero_ne_one (hp0.symm.trans hp)
  have hmu:ActualPDE.surfaceArea Γ univ=0:=by simpa only [ae_iff,not_false_eq_true,Set.ofPred_true] using hfalse
  exact (CompleteFiniteType.actual_area_positive Γ).ne' hmu

/-- A normalized actual CONSTANT domain vector before ALL positive
modes. It supplies exactly one additional independent zero mode, which
is what removes the minus-one in the later net bound. -/
theorem exists_actual_unit_constant :
    ∃u:(ActualOperator.laplacian Γ hG).domain,
      ‖(u:ActualPDE.L2Space Γ)‖=1 ∧ (ActualOperator.laplacian Γ hG) u=0 ∧
      ∀lam:ℝ,0<lam→∀v:ActualPDE.L2Space Γ,
        v∈PartialSpectral.eigenspace (ActualOperator.laplacian Γ hG) lam→
        inner ℂ (u:ActualPDE.L2Space Γ) v=0 := by
  obtain ⟨hd,hzero⟩:=(mem_eigenspace_iff _ _ _).mp (source_oneL2_mem_eigenspace_zero Γ hG)
  simp only [Complex.ofReal_zero,zero_smul] at hzero
  let w:(ActualOperator.laplacian Γ hG).domain:=⟨ActualOperator.oneL2 Γ,hd⟩
  let a:ℂ:=(‖ActualOperator.oneL2 Γ‖:ℂ)⁻¹
  have hn:‖ActualOperator.oneL2 Γ‖≠0:=norm_ne_zero_iff.mpr (source_oneL2_ne_zero Γ)
  refine ⟨a • w,?_,?_,?_⟩
  · change ‖a • ActualOperator.oneL2 Γ‖=1
    simp only [norm_smul,a,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ hn
  · change (ActualOperator.laplacian Γ hG).toFun (a • w)=0
    rw [map_smul]
    change a • ((ActualOperator.laplacian Γ hG) ⟨ActualOperator.oneL2 Γ,hd⟩)=0
    rw [hzero,smul_zero]
  · intro lam hlam v hv
    have horth:=partial_eigenspaces_orthogonal (ActualOperator.laplacian Γ hG)
      (source_formal_adjoint Γ hG) 0 lam (ne_of_lt hlam)
    have ho:inner ℂ (ActualOperator.oneL2 Γ) v=0:=
      (Submodule.isOrtho_iff_inner_eq.mp horth) _ (source_oneL2_mem_eigenspace_zero Γ hG) v hv
    change inner ℂ (a • ActualOperator.oneL2 Γ) v=0
    rw [inner_smul_left,ho,mul_zero]
end WP.V5.Spectral.OriginalRayleigh
