import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinFlux

/-! Evaluate the simple-pole derivative on a fixed punctured ring. -/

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

open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open ComplexEtale.Pieces.Moving
variable {w : ℂ → ℝ} {f : ℂ → ℂ} {r R : ℝ}
local notation "A" => (fun z : ℂ => ‖z‖) ⁻¹' Ioo r R
local notation "B" => (fun z : ℂ => ‖z‖) ⁻¹' Icc r R
local notation "T" => Ioo (-π) π

theorem spin_circle (hw : FibreIntegral.Test w) (c : ℂ) (hr : 0 < r) (hR : r ≤ R)
    (ho : ∀ z, R ≤ ‖z‖ → z ∉ tsupport w) :
    (∫ z in A, dz (D₀) (asComplex w) z * (c / z)) =
      ∫ θ in T, -(asComplex w (Beltrami.ray r θ) * c) / 2 := by
  let G := fun z => c / z
  have hn (z : ℂ) (hz : z ∈ B) : z ≠ 0 := norm_pos_iff.mp (hr.trans_le hz.1)
  have ha (z : ℂ) (hz : z ∈ B) : AnalyticAt ℂ G z :=
    analyticAt_const.div analyticAt_id (hn z hz)
  have hs (z : ℂ) (hz : z ∈ B) : SmoothAt (asComplex w * G) z :=
    (asComplex_smooth hw.smooth.contDiffAt).mul ((ha z hz).contDiffAt.restrict_scalars ℝ)
  have he (θ : ℝ) : (asComplex w * G) (Beltrami.ray R θ) = 0 := by
    have h := ho (Beltrami.ray R θ) (by rw [ray_norm,abs_of_pos (hr.trans_le hR)])
    simp [asComplex,image_eq_zero_of_notMem_tsupport h]
  refine Eq.trans ?_ ((spin_flux hr hR hs he).trans ?_)
  · refine setIntegral_congr_fun (measurableSet_Ioo.preimage measurable_norm) fun z hz => ?_
    have hz' : z ∈ B := ⟨hz.1.le,hz.2.le⟩
    rw [dz_mul _ (asComplex_smooth hw.smooth.contDiffAt)
      ((ha z hz').contDiffAt.restrict_scalars ℝ),anti_hol_zero (ha z hz'),mul_zero,add_zero]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
  have hn' : Beltrami.ray r θ ≠ 0 :=
    norm_pos_iff.mp (by rw [ray_norm,abs_of_pos hr]; exact hr)
  simp only [Pi.mul_apply,G]
  field_simp

end Puncture
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Liouville
