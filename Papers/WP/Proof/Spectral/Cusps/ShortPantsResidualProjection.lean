import Papers.WP.Proof.Spectral.Cusps.ShortPantsResidualWindow
import Papers.WP.Proof.Spectral.Cusps.ShortPantsWindowComplement
import Papers.WP.Proof.Spectral.ActualFilledL2Transfer.NormLimit

/-! The residual-count injection from the actual form and the actual
cusp mass bound on the interiors that support the trial subspace. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true

open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal InnerProductSpace

namespace WP.V5.Spectral.ShortPantsResidual

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving PartialSpectral
open WP.V5.DenseSpectral.ActualDualEnergy
open WP.V5.Stage1.CriticalMatching WP.V5.Stage1.CriticalProjection
open WP.V5.Spectral.FilledL2Transfer

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]
variable (D : Cusps.CuspAtlas Γ) (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
local notation "H" => ActualPDE.L2Space Γ
local notation "A" => ActualOperator.laplacian Γ hG
local notation "E" => energy Γ hG
local notation "μ" => OrbitSurface.area Γ

set_option maxHeartbeats 6500000 in
-- Projection injectivity uses the Rayleigh estimates and transported mass on the actual cusp bands.
/-- Projection of the genuine supported trial space to the genuine
residual eigenspaces is injective once the physical cusp bound applies.
The auxiliary positive window can be chosen strictly below epsilon. -/
theorem actual_residual_count_ge_trial_finrank
    (hnc : ¬ IsCompact (univ : Set (ActualPDE.Surface Γ)))
    (hSplit : ∀ lam ∈ Ioo (0 : ℝ) (1 / 4),
      eigenspace A lam = Cusps.cuspidalEigenspace D hG lam ⊔ Cusps.residualEigenspace D hG lam)
    (e t η C : ℝ) (ht : 0 < t) (hte : t < e) (he : e < 1 / 4)
    (hη : 0 ≤ η) (hC : 0 ≤ C) (hSmall : 2 * (C * η + η / t) < 1)
    (U : Set (OrbitSurface Γ)) (hU : MeasurableSet U)
    (V : Submodule ℂ H) [FiniteDimensional ℂ V]
    (hV : V ≤ (ActualOperator.laplacian Γ hG).kerᗮ)
    (hTrial : ∀ f ∈ V, E f ≤ ENNReal.ofReal (η * ‖f‖ ^ 2) ∧
      ∀ᵐ p ∂μ, p ∉ U → (f : H) p = 0)
    (hCusp : ∀ u ∈ actualWindowSpace Γ hG t, u ∈ Cusps.cuspidalSubspace D → E u ≠ ⊤ →
      (∫⁻ p in U, ENNReal.ofReal (‖(u : H) p‖ ^ 2) ∂μ) ≤ ENNReal.ofReal C * E u) :
    (Module.finrank ℂ V : ℝ≥0∞) ≤ residualPantsCount Γ D hG e := by
  let R := residualWindow Γ D hG t
  let : FiniteDimensional ℂ R := residualWindow_finite Γ D hG t
  let W := actualWindowSpace Γ hG t
  let : FiniteDimensional ℂ W := actualWindowSpace_finite Γ hG t
  let J : V →ₗ[ℂ] R := R.orthogonalProjectionOnto.toLinearMap.comp V.subtype
  have hJ : Function.Injective J := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro y hy
    apply Subtype.ext
    let f : H := y.val
    change f = 0
    by_contra hne
    have hP : R.starProjection f = 0 := congrArg Subtype.val hy
    have hfR : f ∈ Rᗮ := R.starProjection_apply_eq_zero_iff.mp hP
    let u := actualWindowProjection Γ hG t f
    let v := f-u
    have hsplit : u + v = f := by dsimp [v]; abel
    have huW : u ∈ W := projection_mem_window Γ hG t f
    have huC : u ∈ Cusps.cuspidalSubspace D :=
      actual_window_projection_cuspidal_of_perp_residual Γ D hG hSplit t f hfR
    have hvW : v ∈ Wᗮ := projection_complement_mem Γ hG t f
    have hv0 : v ∈ (ActualOperator.laplacian Γ hG).kerᗮ :=
      _root_.Submodule.sub_mem _ (hV y.property) (actual_window_perp_zero Γ hG t huW)
    let mass (p : H) (x : OrbitSurface Γ) := ENNReal.ofReal (‖p x‖ ^ 2)
    have hFull (p : H) : (∫⁻ x, mass p x ∂μ) = ENNReal.ofReal (‖p‖ ^ 2) := by
      simpa only [mass,Lp.toLp_coeFn] using
        raw_mass_eq_ofReal_toLp_norm_sq μ p (Lp.memLp p)
    have hfEnergy : E f ≤ ENNReal.ofReal (η * ‖f‖ ^ 2) := (hTrial f y.property).1
    have hEnergy := actual_window_form_contracts Γ hG t f
    rw [actualClosedWindowProjection_eq Γ hG t] at hEnergy
    obtain ⟨huE,hvE⟩ := hEnergy
    have hua : (∫⁻ x in U, mass u x ∂μ) ≤
        ENNReal.ofReal C * ENNReal.ofReal (η * ‖f‖ ^ 2) := by
      exact (hCusp u huW huC (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (huE.trans hfEnergy))).trans
        (mul_le_mul' le_rfl (huE.trans hfEnergy))
    have hvBound : ‖v‖ ^ 2 ≤ (η / t) * ‖f‖ ^ 2 := by
      have h := (actual_window_complement_form_ge Γ hG hnc t ht (hte.trans he) v hvW hv0).trans
        (hvE.trans hfEnergy)
      have hr := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
      have hr := (le_div_iff₀ ht).mpr (by linarith only [hr] : ‖v‖ ^ 2 * t ≤ η * ‖f‖ ^ 2)
      exact hr.trans_eq (by ring)
    have hva : (∫⁻ x in U, mass v x ∂μ) ≤ ENNReal.ofReal ((η / t) * ‖f‖ ^ 2) := by
      calc
        _ ≤ ∫⁻ x, mass v x ∂μ := lintegral_mono' Measure.restrict_le_self le_rfl
        _ = _ := hFull v
        _ ≤ _ := ENNReal.ofReal_le_ofReal hvBound
    have hfm : (∫⁻ x in U, mass f x ∂μ) = ENNReal.ofReal (‖f‖ ^ 2) := by
      rw [← hFull f,← lintegral_indicator hU]
      apply lintegral_congr_ae
      filter_upwards [(hTrial f y.property).2] with p hp
      by_cases h : p ∈ U
      · rw [indicator_of_mem h]
      · simp only [indicator_of_notMem h,mass,hp h,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
          ENNReal.ofReal_zero]
    have hpoint : ∀ᵐ x ∂(Measure.restrict μ U), mass f x ≤ 2 * mass u x + 2 * mass v x := by
      filter_upwards [ae_restrict_of_ae (hsplit ▸ Lp.coeFn_add u v)] with x hx
      have hq : ‖u x + v x‖ ^ 2 ≤ 2 * ‖u x‖ ^ 2 + 2 * ‖v x‖ ^ 2 := by
        calc
          _ ≤ (‖u x‖ + ‖v x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _
          _ ≤ _ := by nlinarith [sq_nonneg (‖u x‖ - ‖v x‖)]
      change ENNReal.ofReal (‖f x‖ ^ 2) ≤ 2 * mass u x + 2 * mass v x
      rw [show f x = u x + v x from hx]
      simpa only [mass, ENNReal.ofReal_add (by positivity : 0 ≤ 2 * ‖u x‖ ^ 2)
        (by positivity : 0 ≤ 2 * ‖v x‖ ^ 2), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
        ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hq
    have hmeas (p : H) : AEMeasurable (mass p) (Measure.restrict μ U) :=
      ((Lp.memLp p).aemeasurable.norm.pow_const 2).ennreal_ofReal.restrict
    have hM : ENNReal.ofReal (‖f‖ ^ 2) ≤
        ENNReal.ofReal (2 * (C * η + η / t) * ‖f‖ ^ 2) := by
      calc
        _ = ∫⁻ x in U, mass f x ∂μ := hfm.symm
        _ ≤ ∫⁻ x in U, 2 * mass u x + 2 * mass v x ∂μ := lintegral_mono_ae hpoint
        _ = 2 * (∫⁻ x in U, mass u x ∂μ) + 2 * (∫⁻ x in U, mass v x ∂μ) := by
          have huM : AEMeasurable (fun x => (2:ℝ≥0∞) * mass u x) (Measure.restrict μ U) :=
            aemeasurable_const.mul (hmeas u)
          rw [lintegral_add_left' huM (fun x => 2 * mass v x),
            lintegral_const_mul'' 2 (hmeas u),lintegral_const_mul'' 2 (hmeas v)]
        _ ≤ 2 * (ENNReal.ofReal C * ENNReal.ofReal (η * ‖f‖ ^ 2)) +
            2 * ENNReal.ofReal ((η / t) * ‖f‖ ^ 2) :=
          add_le_add (mul_le_mul' le_rfl hua) (mul_le_mul' le_rfl hva)
        _ = _ := by
          have hDouble (a : ℝ) : (2:ℝ≥0∞) * ENNReal.ofReal a = ENNReal.ofReal (2*a) := by
            have h : ENNReal.ofReal (2*a) = ENNReal.ofReal 2 * ENNReal.ofReal a :=
              ENNReal.ofReal_mul (by norm_num)
            simpa only [ENNReal.ofReal_ofNat] using h.symm
          rw [← ENNReal.ofReal_mul hC,hDouble,hDouble,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
    have hReal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hM
    have hpos : 0 < ‖f‖ ^ 2 := pow_pos (norm_pos_iff.mpr hne) _
    exact (not_lt_of_ge hReal) (by simpa only [one_mul] using mul_lt_mul_of_pos_right hSmall hpos)
  have h := LinearMap.finrank_le_finrank_of_injective hJ
  calc
    (Module.finrank ℂ V : ℝ≥0∞) ≤ (Module.finrank ℂ R : ℝ≥0∞) := by exact_mod_cast h
    _ = Cusps.residualLowMeasure D hG {e | e.val ≤ t} := residual_window_finrank_eq_count Γ D hG t
    _ ≤ residualPantsCount Γ D hG e := measure_mono (fun _ hx => hx.trans_lt hte)

end WP.V5.Spectral.ShortPantsResidual
