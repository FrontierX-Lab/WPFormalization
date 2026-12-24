import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevAiryCoordinate
import Mathlib.Topology.Algebra.ConstMulAction

/-! The original turning chart on a disk of uniform scaled radius. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Set
open scoped Topology

/-- The actual Airy coordinate gives a genuine chart on a disk with radius
proportional to the original deformation scale, lying inside the turning disk. -/
theorem exists_uniform_kapaevAiry_turning_chart :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ a : ℝ, 0 < a →
      ∃ e : OpenPartialHomeomorph ℂ ℂ, (e : ℂ → ℂ) = kapaevAiryCoordinate a ∧
        Metric.ball (0 : ℂ) (ρ * a) ⊆ e.source := by
  obtain ⟨e0, he0, h0⟩ := exists_kapaevAiryOpenPartialHomeomorph (by norm_num : 0 < (1 : ℝ))
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (e0.open_source.mem_nhds h0)
  let ρ := min r 1
  have hρ : 0 < ρ := lt_min hr zero_lt_one
  refine ⟨ρ, hρ, min_le_right _ _, ?_⟩
  intro a ha
  have ha₀ : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  obtain ⟨d, hd, hCoord⟩ := kapaevAiryCoordinate_eq_scaled_unit ha
  let fromOriginal : ℂ ≃ₜ ℂ := Homeomorph.smulOfNeZero ((a : ℂ)⁻¹) (inv_ne_zero ha₀)
  let toOriginal : ℂ ≃ₜ ℂ := Homeomorph.smulOfNeZero d hd
  let e := fromOriginal.toOpenPartialHomeomorph.trans (e0.trans toOriginal.toOpenPartialHomeomorph)
  refine ⟨e, ?_, ?_⟩
  · funext u
    change d * e0 ((a : ℂ)⁻¹ * u) = kapaevAiryCoordinate a u
    rw [show e0 ((a : ℂ)⁻¹ * u) = kapaevAiryCoordinate 1 ((a : ℂ)⁻¹ * u) from congrFun he0 _]
    exact (hCoord u).symm
  · intro u hu
    have huNorm : ‖u‖ < ρ * a := by simpa [Metric.mem_ball, dist_zero_right] using hu
    have hScaled : ‖(a : ℂ)⁻¹ * u‖ < r := by
      rw [norm_mul, norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos ha, ← div_eq_inv_mul]
      apply (div_lt_iff₀ ha).mpr
      exact huNorm.trans_le (mul_le_mul_of_nonneg_right (min_le_left r 1) ha.le)
    have hSrc : (a : ℂ)⁻¹ * u ∈ e0.source :=
      hBall (by simpa [Metric.mem_ball, dist_zero_right] using hScaled)
    change u ∈ (fromOriginal.toOpenPartialHomeomorph.trans
      (e0.trans toOriginal.toOpenPartialHomeomorph)).source
    simpa [OpenPartialHomeomorph.trans_source, fromOriginal, toOriginal, smul_eq_mul] using hSrc

end WP.Analysis.PainleveKapaevSaddleActual
