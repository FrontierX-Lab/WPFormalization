import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealOneMarkedDensity

/-! The unweighted one-dimensional power density in interleaved real coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked

open ComplexEtale ComplexEtale.Pieces WeierstrassProjective WP.Geometry.FubiniStudy


open MeasureTheory

def scalarCoordinates : RealModel 1 ≃ᵐ ℂ :=
  (MeasurableEquiv.piFinTwo (fun _ => ℝ)).trans Complex.measurableEquivRealProd.symm

theorem scalarCoordinates_apply (x : RealModel 1) :
    scalarCoordinates x = complexify 1 x 0 := by
  rw [complexify_one]
  apply Complex.ext
  · rw [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
      neg_zero, add_zero]
    rfl
  rw [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
  rfl

theorem scalarCoordinates_preserving :
    MeasurePreserving scalarCoordinates volume volume :=
  Complex.volume_preserving_equiv_real_prod.symm.comp
    (volume_preserving_piFinTwo (fun _ => ℝ))

theorem power_integral (m : ℕ) (hm : 0 < m) :
    (∫ z : RealModel 1, normalizedCotangentPowerDensity m (complexify 1 z 0)) = (m : ℝ) / 12 := by
  simp_rw [← scalarCoordinates_apply]
  exact (scalarCoordinates_preserving.integral_comp' (normalizedCotangentPowerDensity m)).trans
    (integral_normalizedCotangentPowerDensity m hm)

theorem power_integrable (m : ℕ) (hm : 0 < m) :
    Integrable (fun z : RealModel 1 => normalizedCotangentPowerDensity m (complexify 1 z 0)) := by
  by_contra h
  have h₀ := integral_undef h
  rw [power_integral m hm] at h₀
  exact (by positivity : (0 : ℝ) < (m : ℝ) / 12).ne' h₀

end WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked
