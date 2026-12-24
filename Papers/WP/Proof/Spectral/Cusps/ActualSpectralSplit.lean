import Papers.WP.Proof.Spectral.EisensteinCompleteness.ActualCompleteness
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ActualEisensteinIdentification
import Papers.WP.Proof.Spectral.Cusps.ActualCuspPullback

/-! Actual spectral splitting by orthogonal projection of the compact cusp forces. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory InnerProductSpace
open scoped MatrixGroups UpperHalfPlane ENNReal _root_.Topology InnerProductSpace

namespace WP.V5.Task2.CriticalMoving.Cusps

open WP.Geometry.HyperbolicModel ActualOperator PartialSpectral
open WP.V5.Stage1.EisensteinResidualClassical
open WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
open WP.V5.Stage1.RegularizedHeat.EisensteinResidue

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : CuspAtlas Γ) (hG : GraphSingleValued (closedDifferentialGraph Γ))
local notation "A" => laplacian Γ hG
local notation "H" => ActualOperator.H Γ
local notation "μ" => ActualPDE.surfaceArea Γ

/-- Multiplying the right-half-plane resolvent by its pole factor leaves
the eigenspace projection. The analytic remainder tends to zero. -/
private theorem projected_force_orthogonal (hArea : μ univ ≠ ⊤)
    (σ : ℝ) (hσ : 1 / 2 < σ) (v : ℝ) (hv : σ * (1 - σ) = v)
    (P : H →L[ℂ] H) (R : ℂ → H →L[ℂ] H) (hR : AnalyticAt ℂ R (v : ℂ))
    (hres : ∀ᶠ z in 𝓝[≠] (v : ℂ), IsResolventAt A z →
      partialResolvent A z = ((v : ℂ) - z)⁻¹ • P + R z)
    (j : Fin C.count) {T : ℝ} (hT : C.height j < T)
    (F : ℂ → H) (hF : ∀ s, AnalyticAt ℂ F s ∧
      (F s : ActualPDE.Surface Γ → ℂ) =ᵐ[μ] explicitActualCuspForce Γ C j s T) :
    P (F (σ : ℂ)) ∈ (cuspidalSubspace C)ᗮ := by
  obtain ⟨E, hE⟩ := exists_actual_eisenstein_identification Γ C hArea
  let z := fun s : ℂ => s * (1 - s)
  have hz : z (σ : ℂ) = (v : ℂ) := by simp [z, ← hv]
  have hza : AnalyticAt ℂ z (σ : ℂ) := analyticAt_id.mul (analyticAt_const.sub analyticAt_id)
  let Y := fun s => P (F s) + ((v : ℂ) - z s) • R (z s) (F s)
  have hY : AnalyticAt ℂ Y (σ : ℂ) := by
    have hRa : AnalyticAt ℂ (fun s => R (z s)) (σ : ℂ) :=
      (show AnalyticAt ℂ R (z (σ : ℂ)) by rwa [hz]).comp hza
    have hEval := (ContinuousLinearMap.id ℂ (H →L[ℂ] H)).analyticAt_bilinear
      (R (z (σ : ℂ)), F (σ : ℂ)) |>.comp₂ hRa (hF _).1
    exact ((P.analyticAt _).comp (hF _).1).add ((analyticAt_const.sub hza).smul hEval)
  have hY0 : Y (σ : ℂ) = P (F (σ : ℂ)) := by simp [Y, hz]
  let γ (t : ℝ) := (σ : ℂ) + (t : ℂ) * Complex.I
  have hγ : Tendsto γ (𝓝[>] 0) (𝓝 (σ : ℂ)) :=
    (upper_imaginary_segment_tendsto σ).mono_right nhdsWithin_le_nhds
  have hne (t : ℝ) (ht : 0 < t) : z (γ t) ≠ (v : ℂ) := by
    intro he
    have h := congrArg Complex.im he
    simp [z, γ, Complex.mul_im, Complex.mul_re] at h
    nlinarith only [h, mul_pos ht (sub_pos.mpr hσ)]
  have hzγ : Tendsto (fun t => z (γ t)) (𝓝[>] 0) (𝓝[≠] (v : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · rw [← hz]
      exact hza.continuousAt.tendsto.comp hγ
    · exact eventually_mem_nhdsWithin.mono fun t ht => hne t ht
  intro u hu
  have hlim : Tendsto (fun t => ⟪u, Y (γ t)⟫_ℂ) (𝓝[>] 0) (𝓝 ⟪u, P (F (σ : ℂ))⟫_ℂ) := by
    rw [← hY0]
    exact tendsto_const_nhds.inner (hY.continuousAt.tendsto.comp hγ)
  have he : (fun t => ⟪u, Y (γ t)⟫_ℂ) =ᶠ[𝓝[>] 0] fun _ => 0 := by
    filter_upwards [hzγ.eventually hres, self_mem_nhdsWithin] with t hr ht
    change 0 < t at ht
    have hre : 1 / 2 < (γ t).re := by simpa [γ, Complex.add_re, Complex.mul_re] using hσ
    have him : 0 < (γ t).im := by simpa [γ, Complex.add_im, Complex.mul_im] using ht
    have horth := original_upper_right_remainder_cusp_orthogonal Γ C hG hArea E hE j hT
      F hF u hu (γ t) hre him
    rw [inner_neg_right, neg_eq_zero] at horth
    have hy : Y (γ t) =
        ((v : ℂ) - z (γ t)) • partialResolvent A (z (γ t)) (F (γ t)) := by
      rw [hr (actual_eisenstein_eigenvalue_resolvent Γ hG (γ t) hre him.ne'),
        add_apply, smul_apply, smul_add,
        smul_inv_smul₀ (sub_ne_zero.mpr (hne t ht).symm)]
    rw [hy, inner_smul_right]
    exact mul_eq_zero_of_right _ horth
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' he.symm)

/-- Below the essential spectrum, every vector orthogonal to the residual
eigenspace inside the full eigenspace is cuspidal. This includes the zero mode. -/
theorem actual_low_eigenspace_split [IsFiniteMeasure μ] (v : ℝ)
    (hv : v ∈ Ico (0 : ℝ) (1 / 4)) :
    eigenspace A v = cuspidalEigenspace C hG v ⊔ residualEigenspace C hG v := by
  classical
  let σ := 1 / 2 + Real.sqrt (1 / 4 - v)
  have hs : 0 < Real.sqrt (1 / 4 - v) := Real.sqrt_pos.mpr (sub_pos.mpr hv.2)
  have hσ : 1 / 2 < σ := by dsimp [σ]; linarith
  have hvσ : σ * (1 - σ) = v := by
    dsimp [σ]
    nlinarith only [Real.sq_sqrt (sub_nonneg.mpr hv.2.le)]
  have hvEss : v ∉ essentialRealSpectrum A := fun h => (not_le_of_gt hv.2)
    (actual_essentialRealSpectrum_subset_quarter_ray Γ hG h)
  obtain ⟨P, R, hP, hRange, hFix, hR, hres⟩ := exists_actual_graph_resolvent_laurent A
    (laplacian_selfAdjoint Γ hG) (laplacian_isClosed Γ hG) (laplacian_nonnegative Γ hG)
    v hv.1 hvEss
  let T := 1 + ∑ j, C.height j
  have hT (j : Fin C.count) : C.height j < T := by
    have h := Finset.single_le_sum (fun i _ => (C.height_pos i).le) (Finset.mem_univ j)
    dsimp [T]
    linarith only [h]
  have hArea : μ univ ≠ ⊤ := measure_ne_top _ _
  have hf (j : Fin C.count) := exists_entire_actual_cusp_force Γ C j hArea (hT j)
  choose F hFA hF using hf
  let E := eigenspace A v
  let W := E ⊓ (cuspidalSubspace C)ᗮ
  have hfd : FiniteDimensional ℂ E := ActualOperator.finite_area_eigenspaces Γ hG v
  let _ : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le (show W ≤ E from inf_le_left)
  let _ : CompleteSpace W := FiniteDimensional.complete ℂ W
  have hPF (j : Fin C.count) : P (F j (σ : ℂ)) ∈ W :=
    ⟨hRange _, projected_force_orthogonal C hG hArea σ hσ v hvσ P R hR hres
      j (hT j) (F j) (fun s => ⟨hFA j s, hF j s⟩)⟩
  rw [residualEigenspace, ite_eq_left ⟨hv.1, hv.2⟩]
  change E = (E ⊓ cuspidalSubspace C) ⊔ W
  apply le_antisymm ?_ (sup_le inf_le_left inf_le_left)
  intro u hu
  let p := W.starProjection u
  have hp : p ∈ W := W.starProjection_apply_mem u
  have hh : u - p ∈ E := E.sub_mem hu hp.1
  have horth : u - p ∈ Wᗮ := W.sub_starProjection_mem_orthogonal u
  have hc : u - p ∈ cuspidalSubspace C := by
    apply actual_cuspidal_of_orthogonal_cusp_forces Γ C hG (actual_cusp_fubini_representatives C)
      σ hσ hT (fun j => F j (σ : ℂ)) (fun j => hF j (σ : ℂ)) (u - p) (by rwa [hvσ])
    intro j
    have hz := horth _ (hPF j)
    have hSym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP
    have hinner : ⟪P (F j (σ : ℂ)), u - p⟫_ℂ = ⟪F j (σ : ℂ), P (u - p)⟫_ℂ := hSym _ _
    rw [hFix _ hh] at hinner
    exact inner_eq_zero_symm.mp (hinner.symm.trans hz)
  exact Submodule.mem_sup.mpr ⟨u - p, ⟨hh, hc⟩, p, hp, sub_add_cancel u p⟩

/-- The actual finite-area low spectrum splits with the prescribed multiplicities. -/
theorem actual_spectralSplit [IsFiniteMeasure μ] : SpectralSplitIdentificationTarget C hG :=
  actual_spectralSplit_of_eigenspaces C hG (actual_low_eigenspace_split C hG)

end WP.V5.Task2.CriticalMoving.Cusps
