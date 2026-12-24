import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinGreen

/-! Integration by parts away from a marked point, for the imaginary WP trace. -/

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

theorem spin_parts (hw : FibreIntegral.Test w)
    (hf : ∀ z ∈ tsupport w, SmoothAt f z)
    (hi : Integrable (fun z => w z * (dz (D₀) f z).im)) :
    Integrable (fun z => (dz (D₀) (asComplex w) z * f z).im) ∧
      (∫ z, (dz (D₀) (asComplex w) z * f z).im) =
        -(∫ z, w z * (dz (D₀) f z).im) := by
  let F := asComplex w * f
  have he (z : ℂ) (hz : z ∉ tsupport w) : asComplex w =ᶠ[𝓝 z] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with a ha
    simp [asComplex,ha]
  have ho (z : ℂ) (hz : z ∉ tsupport w) : F =ᶠ[𝓝 z] 0 := by
    filter_upwards [he z hz] with a ha
    simp [F,ha]
  have hs : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.mpr fun z => by
    by_cases hz : z ∈ tsupport w
    · exact (asComplex_smooth hw.smooth.contDiffAt).mul (hf z hz)
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (ho z hz)
  have hc : HasCompactSupport F := by
    refine (show IsCompact (tsupport w) from hw.compact).of_isClosed_subset
      (isClosed_tsupport F) ?_
    exact fun z hz => Classical.byContradiction fun hn =>
      (notMem_tsupport_iff_eventuallyEq.mpr (ho z hn)) hz
  obtain ⟨ha,hb⟩ := spin_green hs hc
  have h : (fun z => (dz (D₀) (asComplex w) z * f z).im) =
      fun z => (dz (D₀) F z).im - w z * (dz (D₀) f z).im := by
    funext z
    by_cases hz : z ∈ tsupport w
    · rw [show F = asComplex w * f from rfl,
        dz_mul _ (asComplex_smooth hw.smooth.contDiffAt) (hf z hz),Complex.add_im]
      simp [asComplex,Complex.mul_im]
    rw [dz_congr (he z hz),dz_congr (ho z hz),image_eq_zero_of_notMem_tsupport hz]
    simp [dz,rd]
  have hm : Integrable (fun z => (dz (D₀) F z).im) := ha.im
  have ht : (∫ z, (dz (D₀) F z).im) = (∫ z, dz (D₀) F z).im := integral_im ha
  rw [h,integral_sub hm hi,ht,hb,Complex.zero_im,zero_sub]
  exact ⟨hm.sub hi,rfl⟩

end Puncture
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Liouville
