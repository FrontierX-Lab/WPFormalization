import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith

/-! A positive horizontal energy bound for a disc cutoff. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped ENNReal

namespace WP.V5.Spectral.PlanarCutoffs

/-- Every horizontal segment with unit drop has energy at least one third.
The affine lower bound for the square avoids assuming integrability of the energy. -/
theorem horizontal_segment_energy (f : ℝ → ℝ) (hf : LocallyLipschitz f)
    (h₀ : f 0 = 1) (h₃ : f 3 = 0) (G : ℝ → ℝ≥0∞)
    (hG : ∀ t, ENNReal.ofReal ((deriv f t) ^ 2) ≤ G t) :
    ENNReal.ofReal (1 / 3) ≤ ∫⁻ t, G t := by
  obtain ⟨K, hK⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (show IsCompact (uIcc (0 : ℝ) 3) from isCompact_uIcc)
  have hac := hK.absolutelyContinuousOnInterval
  have hder := hac.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 3), h₀, h₃] at hder
  let q (x : ℝ) := (-2 / 3) * deriv f x - 1 / 9
  have hdi : Integrable (deriv f) (volume.restrict (Ioc 0 3)) :=
    hac.intervalIntegrable_deriv.1
  have hci : Integrable (fun _ : ℝ => (1 / 9 : ℝ)) (volume.restrict (Ioc 0 3)) :=
    integrable_const _
  have hqi : Integrable q (volume.restrict (Ioc 0 3)) :=
    (hdi.const_mul (-2 / 3 : ℝ)).sub hci
  have hq : ∫ x in Ioc (0 : ℝ) 3, q x = 1 / 3 := by
    dsimp only [q]
    rw [integral_sub (hdi.const_mul _) hci, integral_const_mul, hder, setIntegral_const]
    norm_num [Real.volume_real_Ioc]
  calc
    _ = ENNReal.ofReal (∫ x in Ioc (0 : ℝ) 3, q x) := by rw [hq]
    _ ≤ ENNReal.ofReal (∫ x in Ioc (0 : ℝ) 3, max (q x) 0) :=
      ENNReal.ofReal_le_ofReal (integral_mono hqi hqi.pos_part fun x => le_max_left _ _)
    _ = ∫⁻ x in Ioc (0 : ℝ) 3, ENNReal.ofReal (max (q x) 0) :=
      ofReal_integral_eq_lintegral_ofReal hqi.pos_part
        (Eventually.of_forall fun _ => le_max_right _ _)
    _ ≤ ∫⁻ x in Ioc (0 : ℝ) 3, G x := by
      refine lintegral_mono fun x => le_trans (ENNReal.ofReal_le_ofReal ?_) (hG x)
      refine max_le ?_ (sq_nonneg _)
      dsimp only [q]
      nlinarith [sq_nonneg (deriv f x + 1 / 3)]
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- A fixed ball on which a disc cutoff is one gives a uniform positive
lower bound for every measurable majorant of its squared horizontal derivative. -/
theorem disc_line_capacity (z₀ : ℂ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (F : ℂ → ℝ) (_ : LocallyLipschitz F)
      (_ : ∀ z ∈ Metric.ball z₀ ρ, F z = 1) (_ : ∀ z : ℂ, 1 ≤ ‖z‖ → F z = 0)
      (g : ℂ → ℝ≥0∞) (_ : Measurable g)
      (_ : ∀ z : ℂ, ENNReal.ofReal ((deriv (fun t : ℝ => F (z + (t : ℂ))) 0) ^ 2) ≤ g z),
      ENNReal.ofReal c ≤ ∫⁻ z, g z := by
  refine ⟨1 / 3 * (ρ - -ρ), mul_pos (by norm_num) (by linarith), ?_⟩
  intro F hF hone hzero g hg hbound
  have hz : ‖z₀‖ < 1 := by
    by_contra! h
    have h1 := hone z₀ (Metric.mem_ball_self hρ)
    exact one_ne_zero (h1.symm.trans (hzero z₀ h))
  let a (y : ℝ) := z₀ + (y : ℂ) * Complex.I
  let k (z : ℂ) := g (z₀ + z)
  have hk : Measurable k := hg.comp (measurable_const.add measurable_id)
  let e := Complex.measurableEquivRealProd.symm
  have he : MeasurePreserving e volume volume :=
    Complex.volume_preserving_equiv_real_prod.symm _
  have heq (x y : ℝ) : a y + (x : ℂ) = z₀ + e (x, y) := by
    apply Complex.ext <;> simp [a, e]
  have hline (y : ℝ) (hy : y ∈ Ioo (-ρ) ρ) :
      ENNReal.ofReal (1 / 3) ≤ ∫⁻ x : ℝ, k (e (x, y)) := by
    let f (x : ℝ) := F (a y + (x : ℂ))
    have hi : Isometry (fun x : ℝ => a y + (x : ℂ)) :=
      (isometry_add_left (a y)).comp Complex.isometry_ofReal
    have hfl : LocallyLipschitz f := hF.comp hi.lipschitzWith.locallyLipschitz
    refine horizontal_segment_energy f hfl ?_ ?_ _ ?_
    · apply hone
      simpa [Metric.mem_ball, a, dist_eq_norm] using (abs_lt.mpr hy)
    · apply hzero
      have hx := (abs_lt.mp ((Complex.abs_re_le_norm z₀).trans_lt hz)).1
      refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      simp [a]
      linarith
    · intro x
      have hder : deriv (fun t : ℝ => F (a y + (x : ℂ) + (t : ℂ))) 0 = deriv f x := by
        simpa [f, add_assoc] using deriv_comp_const_add f x 0
      rw [← hder]
      refine (hbound _).trans_eq ?_
      rw [heq]
  calc
    _ = ∫⁻ _ : ℝ in Ioo (-ρ) ρ, ENNReal.ofReal (1 / 3) := by
      rw [setLIntegral_const, Real.volume_Ioo, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    _ ≤ ∫⁻ y in Ioo (-ρ) ρ, ∫⁻ x : ℝ, k (e (x, y)) := by
      exact lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono hline)
    _ ≤ ∫⁻ y : ℝ, ∫⁻ x : ℝ, k (e (x, y)) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ p : ℝ × ℝ, k (e p) := by
      rw [Measure.volume_eq_prod]
      exact (lintegral_prod_symm (fun p => k (e p)) (hk.comp he.measurable).aemeasurable).symm
    _ = ∫⁻ z, k z := he.lintegral_comp hk
    _ = ∫⁻ z, g z := lintegral_add_left_eq_self g z₀

end WP.V5.Spectral.PlanarCutoffs
end
