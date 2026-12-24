import Papers.WP.Proof.Spectral.ActualLaplacian.QuotientSmoothCutoffs
import Papers.WP.Proof.Spectral.ActualLaplacian.ActualAdjointEigenRepresentative
import Math.Analysis.PositiveDeficiency
import Papers.WP.Proof.Spectral.ActualLaplacian.Caccioppoli
import Papers.WP.Proof.Spectral.ActualLaplacian.NativeClosedLaplacianFacts

noncomputable section

open Filter MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ContDiff ENNReal Topology

namespace WP.V5.Task2.CriticalMoving.ActualOperator

open PartialSpectral WP.Geometry.HyperbolicModel
open WP.V5.Spectral.OperatorFormCore

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem actual_negative_eigen_null
    (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsEigenSection Γ (-1) u) :
    u =ᵐ[ActualPDE.surfaceArea Γ] (0 : ActualPDE.Surface Γ → ℂ) := by
  obtain ⟨C, hC, χ, hχ⟩ := exists_actual_smooth_cutoffs Γ
  let μ := ActualPDE.surfaceArea Γ
  let w (x : ActualPDE.Surface Γ) := ‖u x‖ ^ 2
  have hw : Integrable w μ :=
    (memLp_two_iff_integrable_sq_norm hu.1.2.aestronglyMeasurable).1 hu.1.2
  let m := ∫ x, w x ∂μ
  have hM : 0 ≤ m := integral_nonneg (fun x => sq_nonneg _)
  have hχCont (n : ℕ) : Continuous (χ n) := by
    apply (OrbitSurface.continuous_iff Γ _).mpr
    have hs := (hχ n).2.2.1.continuousOn.comp_continuous UpperHalfPlane.continuous_coe
      (fun z => z.im_pos)
    have he (z : ℍ) :
        (ActualPDE.zeroExtendedLift Γ (fun x => (χ n x : ℂ)) (z : ℂ)).re =
          χ n (OrbitSurface.projection Γ z) := by
      simp [ActualPDE.zeroExtendedLift, z.im_pos]
    convert Complex.continuous_re.comp hs using 1
    exact funext (fun z => (he z).symm)
  have hDCT : Tendsto (fun n : ℕ => ∫ x, (χ n x) ^ 2 * w x ∂μ) atTop (𝓝 m) := by
    apply tendsto_integral_of_dominated_convergence w
      (fun n => (hχCont n |>.pow 2).aestronglyMeasurable.mul hw.aestronglyMeasurable) hw
    · intro n
      exact ae_of_all _ (fun x => by
        have hb := (hχ n).2.1 x
        rw [Real.norm_of_nonneg (by dsimp [w]; positivity)]
        have hc : (χ n x) ^ 2 ≤ 1 := by
          simpa only [one_pow] using pow_le_pow_left₀ hb.1 hb.2 2
        change (χ n x) ^ 2 * w x ≤ w x
        exact (mul_le_mul_of_nonneg_right hc (sq_nonneg ‖u x‖)).trans_eq (one_mul _))
    · apply ae_of_all
      intro x
      apply tendsto_const_nhds.congr'
      filter_upwards [(hχ 0).2.2.2.2 x] with n hn
      simp only [Pi.mul_apply, Pi.pow_apply, hn, one_pow, one_mul]
  let q (n : ℕ) := 2 * (C / ((n : ℝ) + 1)) ^ 2
  have hQ (n : ℕ) : 0 ≤ q n := by dsimp only [q]; positivity
  have hT : Tendsto (fun n : ℕ => q n * m) atTop (𝓝 0) := by
    have hN : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop
    have h := ((hN.const_div_atTop C).pow 2).const_mul 2
    simpa only [q, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul] using h.mul tendsto_const_nhds
  have hCut (n : ℕ) : (∫ x, (χ n x) ^ 2 * w x ∂μ) ≤ q n * m :=
    smooth_cutoff_negative_eigen_mass_le Γ hu (hχ n).2.2.1 (hχ n).1 (hQ n)
      (ae_of_all _ (hχ n).2.2.2.1)
  have hZero : m = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto' hDCT hT hCut) hM
  have h := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun x => sq_nonneg ‖u x‖) hw).mp hZero
  filter_upwards [h] with x hx
  have hx' : ‖u x‖ = 0 := (sq_eq_zero_iff).mp hx
  exact norm_eq_zero.mp hx'

/-- The full actual compact-core graph closes to a self-adjoint operator. -/
theorem actual_laplacian_selfAdjoint_from_cutoffs
    (hC : GraphSingleValued (closedDifferentialGraph Γ)) :
    IsSelfAdjoint (laplacian Γ hC) := by
  let A := laplacian Γ hC
  have hDense := actual_laplacian_dense Γ hC
  apply selfAdjoint_of_nonnegative_of_adjoint_neg_one A hDense (actual_laplacian_closed Γ hC)
    (actual_laplacian_formal_symmetry Γ hC) (actual_laplacian_nonnegative Γ hC)
  intro f hf
  have hCore : (f, ((-1 : ℝ) : ℂ) • f) ∈ (compactCoreGraph Γ).adjoint := by
    rw [A.adjoint_graph_eq_graph_adjoint hDense] at hf
    apply (Submodule.mem_adjoint_iff _ _).mpr
    intro x y hxy
    simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] using
      (Submodule.mem_adjoint_iff _ _).mp hf x y (compactGraph_le_laplacian_graph Γ hC hxy)
  obtain ⟨u, hu, hEq⟩ := actual_adjoint_eigenvector_has_smooth_section Γ f (-1) hCore
  have h := hEq.symm.trans (actual_negative_eigen_null Γ u hu)
  apply Lp.ext
  exact h.trans (Lp.coeFn_zero ℂ 2 (ActualPDE.surfaceArea Γ)).symm

end WP.V5.Task2.CriticalMoving.ActualOperator
