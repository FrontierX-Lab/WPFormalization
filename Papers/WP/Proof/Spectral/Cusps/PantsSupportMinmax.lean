import Papers.WP.Proof.Spectral.Cusps.PantsSupportCenter
import Papers.WP.Proof.Geometry.ActualFermiNeumann.ApprovedActualCompleteFormMinmax
import Papers.WP.Proof.Spectral.Supercritical.PointPrefix.Identity

/-! A single short pair of pants gives a positive mode after centering. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Spectral.ShortPantsResidual

open Set MeasureTheory WP.V5.DenseGeometry WP.V5.DenseSpectral
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Stage1.FermiCollar.ApprovedClassical WP.V5.Spectral.FunnelModes
open scoped UpperHalfPlane MatrixGroups ENNReal InnerProductSpace

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

/-- The nonzero direction survives centering because its support has at most
half the area. Its Rayleigh quotient increases by at most a factor of sixteen. -/
theorem pants_support_minmax
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hnc : ¬ IsCompact (univ : Set (ActualPDE.Surface Γ)))
    (W : Submodule ℂ (ActualOperator.H Γ)) (hW : FiniteDimensional ℂ W)
    (hrank : Module.finrank ℂ W = 1)
    (S : Set (ActualPDE.Surface Γ)) (hS : MeasurableSet S)
    (harea : 0 < (ActualPDE.surfaceArea Γ).real univ)
    (hsmall : 2 * (ActualPDE.surfaceArea Γ).real S ≤ (ActualPDE.surfaceArea Γ).real univ)
    (L : ℝ) (hp : 0 < L) (hL : 96 * L < 1 / 4)
    (hw : ∀ y ∈ W, ActualDualEnergy.energy Γ hG y ≤ ENNReal.ofReal (6 * L * ‖y‖ ^ 2) ∧
      ∀ᵐ p ∂ActualPDE.surfaceArea Γ, p ∉ S → (y : ActualOperator.H Γ) p = 0) :
    1 ≤ ActualOperator.lowEnergyMeasure Γ hG {x | x.val ≤ 96 * L} := by
  let J := (centerCapTrial (ActualOperator.oneL2 Γ)).comp W.subtype
  have hn (w : W) : ‖(w : ActualOperator.H Γ)‖ ≤ 4 * ‖J w‖ :=
    pants_support_center_norm Γ w S hS (hw w w.property).2 harea hsmall
  have hi : Function.Injective J := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro w hw
    have h := hn w
    rw [hw, norm_zero, mul_zero] at h
    exact Subtype.ext (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  let V := LinearMap.range J
  have hdim : Module.finrank ℂ V = 1 :=
    (LinearMap.finrank_range_of_inj hi).trans hrank
  have hperp : V ≤ (ActualOperator.laplacian Γ hG).kerᗮ := by
    have hker : eigenspace (ActualOperator.laplacian Γ hG) 0 =
        (ActualOperator.laplacian Γ hG).ker := by simp [eigenspace, LinearPMap.ker]
    rw [← hker, ActualOperator.zero_eigenspace_eq_constants Γ hG]
    rintro _ ⟨w, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (centerCapTrial_inner_zero (OriginalRayleigh.source_oneL2_ne_zero Γ) w.val)
  have he (f : ActualOperator.H Γ) (hf : f ∈ V) :
      ActualDualEnergy.energy Γ hG f ≤ ENNReal.ofReal (96 * L * ‖f‖ ^ 2) := by
    obtain ⟨w, rfl⟩ := hf
    refine (actual_energy_centerCapTrial Γ hG w.val).trans_le ?_
    apply (hw w w.property).1.trans
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ 6 * L * (4 * ‖J w‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hn w) 2) (by positivity)
      _ = _ := by ring
  have hEss : essentialRealSpectrum (ActualOperator.laplacian Γ hG) ∩ Iio (1 / 4 : ℝ) = ∅ := by
    rw [(ActualOperator.finite_area_noncompact_spectrum Γ hG hnc).2.1, Ici_inter_Iio, Ico_self]
  rw [WP.V5.Stage1.PointPrefix.actual_lowEnergy_prefix_eq_point Γ hG (96 * L) hL]
  have h := actual_complete_form_minmax Γ hG (ActualOperator.laplacian_selfAdjoint Γ hG)
    (ActualOperator.laplacian_nonnegative Γ hG) (1 / 4) (by norm_num) hEss V
    (LinearMap.finiteDimensional_range J) hperp (96 * L) (by positivity) hL he
  simpa only [hdim, Nat.cast_one] using h

end WP.V5.Spectral.ShortPantsResidual
