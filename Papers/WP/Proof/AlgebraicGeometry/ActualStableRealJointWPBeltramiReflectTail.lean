import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiReflectAnalytic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! Finite Dirichlet energy at infinity of a holomorphic germ in inverse coordinates. -/

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Set Metric
open scoped ENNReal Topology ContDiff ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

private theorem bracket_sq :
    MemLp (fun z : ℂ => (1 + ‖z‖ ^ 2)⁻¹) 2 volume := by
  apply (memLp_two_iff_integrable_sq (Measurable.aestronglyMeasurable (by fun_prop))).mpr
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℂ) (μ := volume) (r := 4)
    (by norm_num)
  convert h using 1
  ext z
  rw [show -(4 : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
    Real.rpow_natCast, inv_pow]

private theorem tail_formula {f : ℂ → ℂ} {z a : ℂ} (h : HasDerivAt f a z) :
    dz f z = 2 * a ∧ dbar f z = 0 := by
  have hf (v : ℂ) : fderiv ℝ f z v = v * a := by
    rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]
    rfl
  simp only [dz, dbar, hf, one_mul, ← mul_assoc, Complex.I_mul_I]
  constructor <;> ring

theorem tail_energy {f g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    (he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z⁻¹ = g z) :
    ∃ R : ℝ, 1 < R ∧ MemLp (dz f) 2 (volume.restrict {z | R < ‖z‖}) ∧
      MemLp (dbar f) 2 (volume.restrict {z | R < ‖z‖}) := by
  let C := ‖deriv g 0‖ + 1
  have hb : ∀ᶠ z in 𝓝 (0 : ℂ), ‖deriv g z‖ < C :=
    hg.deriv.continuousAt.norm.eventually (gt_mem_nhds (by dsimp [C]; linarith))
  obtain ⟨r, hr, hu⟩ := Metric.mem_nhds_iff.mp
    ((hg.eventually_analyticAt.and hb).and (eventually_nhdsWithin_iff.mp he))
  let R := 2 + r⁻¹
  let U := {z : ℂ | R < ‖z‖}
  have hR : 1 < R := by dsimp [R]; linarith [inv_pos.mpr hr]
  have ho : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hi {z : ℂ} (hz : z ∈ U) :
      z ≠ 0 ∧ AnalyticAt ℂ g z⁻¹ ∧ ‖deriv g z⁻¹‖ < C ∧ f z = g z⁻¹ := by
    change R < ‖z‖ at hz
    have hp := zero_lt_one.trans (hR.trans hz)
    have hn := norm_pos_iff.mp hp
    have ht : ‖z‖⁻¹ < r := (inv_lt_comm₀ hp hr).mpr (by unfold R at hz; linarith)
    have hk := hu (show z⁻¹ ∈ ball (0 : ℂ) r by simpa [mem_ball] using ht)
    exact ⟨hn, hk.1.1, hk.1.2, by simpa using hk.2 (inv_ne_zero hn)⟩
  have hd (z : ℂ) (hz : z ∈ U) :
      dz f z = 2 * (deriv g z⁻¹ * (-(z ^ 2)⁻¹)) ∧ dbar f z = 0 := by
    have hs := ((hi hz).2.1.differentiableAt.hasDerivAt.comp z (hasDerivAt_inv (hi hz).1))
    exact tail_formula (hs.congr_of_eventuallyEq ((ho.eventually_mem hz).mono
      fun _ hw => (hi hw).2.2.2))
  have hc : ContinuousOn (dz f) U := by
    apply ContinuousOn.congr (f := fun z : ℂ => 2 * (deriv g z⁻¹ * (-(z ^ 2)⁻¹))) _
      (fun z hz => (hd z hz).1)
    intro z hz
    apply ContinuousAt.continuousWithinAt
    exact continuousAt_const.mul
      (((hi hz).2.1.deriv.continuousAt.comp (continuousAt_inv₀ (hi hz).1)).mul
        ((continuousAt_id.pow 2).inv₀ (pow_ne_zero _ (hi hz).1)).neg)
  refine ⟨R, hR, (bracket_sq.restrict U).of_le_mul (c := 4 * C)
    (hc.aestronglyMeasurable ho.measurableSet) ?_, ?_⟩
  · filter_upwards [self_mem_ae_restrict ho.measurableSet] with z hz
    have hp : 1 < ‖z‖ := hR.trans hz
    have hn : 0 < ‖z‖ := zero_lt_one.trans hp
    have hs : 1 ≤ ‖z‖ ^ 2 := one_le_pow₀ hp.le
    rw [(hd z hz).1, norm_mul, norm_mul, norm_neg, norm_inv, norm_pow,
      Real.norm_of_nonneg (by positivity : 0 ≤ (1 + ‖z‖ ^ 2)⁻¹)]
    norm_num
    calc
      _ ≤ 2 * (C * (‖z‖ ^ 2)⁻¹) := by gcongr; exact (hi hz).2.2.1.le
      _ ≤ _ := by
        have hC : 0 ≤ C := by unfold C; positivity
        field_simp
        nlinarith [mul_le_mul_of_nonneg_left hs hC]
  · apply (MemLp.zero (ε := ℂ)).ae_eq
    filter_upwards [self_mem_ae_restrict ho.measurableSet] with z hz
    exact (hd z hz).2.symm

end WP.Analysis.PlanarRegularity.Beltrami
