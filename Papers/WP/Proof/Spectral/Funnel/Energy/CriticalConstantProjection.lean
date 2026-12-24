import Papers.WP.Proof.Spectral.Dense.CuspPenalty.CenteredTrialNorm
import Papers.WP.Proof.Geometry.ActualCompleteFiniteType
import Papers.WP.Proof.Spectral.ZeroModes.SmoothPdeDomain
import Papers.WP.Proof.Spectral.OriginalRayleigh.Constant

/-! The orthogonal constant projection in (15.19) on the original
finite-area quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Finset
open scoped ENNReal UpperHalfPlane MatrixGroups InnerProductSpace BigOperators

namespace WP.V5.Spectral.FunnelModes
open WP.V5.DenseGeometry WP.V5.DenseSpectral
open WP.V5.Spectral.FunnelSmallSpectrumProof
open WP.V5.Task2.CriticalMoving ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

local notation "μ" => ActualPDE.surfaceArea Γ

private theorem oneL2_ae_one :
    ⇑(oneL2 Γ) =ᵐ[μ] (fun _ => (1:ℂ)) :=
  MemLp.coeFn_toLp (memLp_const _)

private theorem oneL2_squared_norm : ‖oneL2 Γ‖^2 = (μ).real univ := by
  rw [←inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def]
  have h : (fun x => inner ℂ (oneL2 Γ x) (oneL2 Γ x)) =ᵐ[μ] (fun _ => (1:ℂ)) := by
    filter_upwards [oneL2_ae_one Γ] with x hx
    rw [hx, RCLike.inner_apply, map_one, mul_one]
  rw [integral_congr_ae h, integral_const]
  simp

private theorem oneL2_inner_eq_integral (w : ActualOperator.H Γ) : inner ℂ (oneL2 Γ) w = ∫ x, w x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [oneL2_ae_one Γ] with x hx
  rw [hx,RCLike.inner_apply,map_one,mul_one]

/-- Subtracting the actual constant mode preserves the original closed
quadratic form, including on its full weak domain. -/
theorem actual_energy_centerCapTrial
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (w : ActualOperator.H Γ) :
    ActualDualEnergy.energy Γ hG (centerCapTrial (oneL2 Γ) w) =
      ActualDualEnergy.energy Γ hG w := by
  let A := laplacian Γ hG
  let e := oneL2 Γ
  have hZ : e ∈ eigenspace A 0 :=
    pde_eigenL2Vectors_subset_eigenspace Γ hG 0
      ⟨fun _ => 1,OriginalRayleigh.source_constant_one_pde Γ,rfl⟩
  obtain ⟨he,hAe⟩ := (mem_eigenspace_iff A 0 e).mp hZ
  have hAe' : A ⟨e,he⟩ = 0 := by simpa using hAe
  have hAdj : A.IsFormalAdjoint A := by
    have hSelf := laplacian_selfAdjoint Γ hG
    have hf := LinearPMap.adjoint_isFormalAdjoint (T := A) hSelf.dense_domain
    rw [LinearPMap.isSelfAdjoint_def.mp hSelf] at hf
    exact hf
  unfold ActualDualEnergy.energy
  apply iSup_congr
  intro v
  have hOrth : inner ℂ e (A v) = 0 := by
    have h := hAdj ⟨e,he⟩ v
    rw [hAe',inner_zero_left] at h
    exact h.symm
  have hInner : inner ℂ (centerCapTrial e w) (A v) = inner ℂ w (A v) := by
    rw [centerCapTrial_apply,inner_sub_left,inner_smul_left,hOrth,mul_zero,sub_zero]
  rw [hInner]

/-- Equation (15.19), with the same L² mass and weak energy on the
original surface. The bound uses the individual squared L¹ budgets. -/
theorem actual_critical_constant_projection {k : ℕ}
    (hG : GraphSingleValued (closedDifferentialGraph Γ))
    (v : Fin k → ActualOperator.H Γ) (C : ℝ) (hC : 0 ≤ C)
    (V : Fin k → Set (ActualPDE.Surface Γ))
    (hdis : Pairwise (fun i j => Disjoint (V i) (V j)))
    (hSupport : ∀ i, ∀ᵐ x ∂μ, x ∉ V i → v i x = 0)
    (hNorm : ∀ i, ‖v i‖=1)
    (hMean : ∀ i, (∫ x, ‖v i x‖ ∂μ)^2 ≤ C)
    (a : Fin k → ℂ) :
    let u := ∑ i, a i • v i
    let Pu := centerCapTrial (oneL2 Γ) u
    (1-(k:ℝ)*C/((μ).real univ))*(∑ i, ‖a i‖^2) ≤ ‖Pu‖^2 ∧
      ActualDualEnergy.energy Γ hG Pu = ActualDualEnergy.energy Γ hG u := by
  intro u Pu
  refine ⟨?_,actual_energy_centerCapTrial Γ hG _⟩
  let K := Real.sqrt C
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hK' : K^2 = C := Real.sq_sqrt hC
  have hArea : 0 < (μ).real univ :=
    ENNReal.toReal_pos (WP.Geometry.HyperbolicModel.CompleteFiniteType.actual_area_positive Γ).ne'
      (measure_ne_top _ _)
  have hOne : oneL2 Γ ≠ 0 := by
    intro h
    have hMass := oneL2_squared_norm Γ
    rw [h,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0)] at hMass
    exact hArea.ne' hMass.symm
  have hOrt (i j : Fin k) (hij : i ≠ j) : inner ℂ (v i) (v j) = 0 := by
    rw [L2.inner_def]
    have h : (fun x => inner ℂ (v i x) (v j x)) =ᵐ[μ] (fun _ => 0) := by
      filter_upwards [hSupport i,hSupport j] with x hi hj
      by_cases hx : x ∈ V i
      · rw [hj (fun hy => Set.disjoint_left.mp (hdis hij) hx hy),inner_zero_right]
      · rw [hi hx,inner_zero_left]
    rw [integral_congr_ae h,integral_zero]
  have hInt (i : Fin k) : ‖inner ℂ (oneL2 Γ) (v i)‖ ≤ K := by
    have hq : 0 ≤ ∫ x, ‖v i x‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
    have hB : (∫ x, ‖v i x‖ ∂μ) ≤ K := (sq_le_sq₀ hq hK).mp ((hMean i).trans_eq hK'.symm)
    rw [oneL2_inner_eq_integral Γ]
    exact (norm_integral_le_integral_norm (fun x => v i x)).trans hB
  have hm (i : Fin k) : K-(K-1) ≤ ‖v i‖^2 := by rw [hNorm i]; ring_nf; exact le_rfl
  have hB := centered_disjoint_trial_norm (oneL2 Γ) hOne v (fun _ => K)
    (fun _ => K-1) (fun _ => hK) hOrt hm hInt a
  refine le_trans ?_ hB
  simp only [sub_sub_cancel, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul,oneL2_squared_norm Γ,←Finset.sum_mul]
  rw [←hK']
  ring_nf
  exact le_rfl

end WP.V5.Spectral.FunnelModes
