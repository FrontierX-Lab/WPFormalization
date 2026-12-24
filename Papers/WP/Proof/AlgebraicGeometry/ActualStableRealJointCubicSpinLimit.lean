import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinShield

/-! The exact boundary term for an integrable imaginary derivative on a punctured disc. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter
open scoped Topology ContDiff ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Liouville

local notation "D₀" => mirror ((1, Complex.I) : ℂ × ℂ)


namespace Puncture
open MeasureTheory Set Metric
open scoped Real

open ComplexEtale.Pieces.Moving
variable {w : ℂ → ℝ} {f : ℂ → ℂ}

theorem spin_shield (hw : FibreIntegral.Test w)
    (hf : ∀ z ∈ tsupport w, z ≠ 0 → SmoothAt f z)
    (hi : Integrable (fun z => w z * (dz (D₀) f z).im)) (j : ℕ) :
    Integrable (fun z => (dz (D₀) (asComplex (shield w j)) z * f z).im) ∧
      (∫ z, (dz (D₀) (asComplex (shield w j)) z * f z).im) =
        -(∫ z, shield w j z * (dz (D₀) f z).im) := by
  have ha := annulus_smooth (by positivity : 0 < (j : ℝ) + 1)
  apply spin_parts ⟨hw.smooth.mul ha,hw.compact.mul_right⟩
    (fun z hz => hf z (shield_support w j hz).1 (shield_support w j hz).2)
  simp only [mul_right_comm (w _)]
  exact hi.mul_bdd ha.continuous.aestronglyMeasurable (c := 1) (by
    filter_upwards with z
    exact (Real.norm_of_nonneg (annulus_range _ _).1).le.trans (annulus_range _ _).2)

theorem spin_shield_limit (hw : FibreIntegral.Test w)
    (hf : ∀ z ∈ tsupport w, z ≠ 0 → SmoothAt f z)
    (hi : Integrable (fun z => w z * (dz (D₀) f z).im)) :
    Tendsto (fun j => ∫ z, (dz (D₀) (asComplex (shield w j)) z * f z).im)
      atTop (𝓝 (-(∫ z, w z * (dz (D₀) f z).im))) := by
  have hs (j : ℕ) := (spin_shield hw hf hi j).2
  simp_rw [hs]
  apply Tendsto.neg
  refine tendsto_integral_of_dominated_convergence
    (fun z => ‖w z * (dz (D₀) f z).im‖) ?_ hi.norm ?_ ?_
  · intro j
    simp only [shield,Pi.mul_apply,mul_right_comm (w _)]
    exact hi.aestronglyMeasurable.mul
      (annulus_smooth (by positivity : 0 < (j : ℝ) + 1)).continuous.aestronglyMeasurable
  · intro j
    filter_upwards with z
    rw [shield,Pi.mul_apply,mul_right_comm,norm_mul]
    apply mul_le_of_le_one_right (norm_nonneg _)
    exact (Real.norm_of_nonneg (annulus_range _ _).1).le.trans (annulus_range _ _).2
  filter_upwards [no_origin] with z hz
  apply tendsto_const_nhds.congr'
  filter_upwards [annulus_eventually hz] with j hj
  rw [shield,Pi.mul_apply,hj.self_of_nhds,Pi.one_apply,mul_one]

end Puncture
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Liouville
