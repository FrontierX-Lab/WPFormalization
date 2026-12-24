import Papers.WP.Proof.Local.ConformalWitness.FiniteCuspCap.ActualDepthDisks
import Mathlib.Analysis.SpecialFunctions.Arsinh

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.CuspDepthTransition
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.FiniteCuspCap Set

/-- The exact range of the physical displacement-cut radius; its inverse
is explicitly derived, not supplied as a chart/depth compatibility field. -/
theorem exists_depth_of_radius (r:ℝ) (hr:0<r) (hr1:r<1):
    ∃d:ℝ,0<d ∧ cuspDiskRadius d=r:=by
  have hlog:Real.log r<0:=Real.log_neg hr hr1
  let d:=Real.arsinh (Real.pi/(-Real.log r))
  have hd:0<d:=Real.arsinh_pos_iff.mpr (div_pos Real.pi_pos (neg_pos.mpr hlog))
  refine ⟨d,hd,?_⟩
  unfold cuspDiskRadius d
  rw [Real.sinh_arsinh]
  have he:-Real.pi/(Real.pi/(-Real.log r))=Real.log r:=by
    field_simp
  rw [he,Real.exp_log hr]

/-- Every smaller physical radius belongs to a genuinely smaller positive
cut. This exact quantified range will compare actual source/class charts. -/
theorem exists_smaller_depth_of_radius (e r:ℝ) (he:0<e) (hr:0<r)
    (hre:r<cuspDiskRadius e):
    ∃d:ℝ,0<d ∧ d<e ∧ cuspDiskRadius d=r:=by
  obtain ⟨d,hd,hdr⟩:=exists_depth_of_radius r hr (hre.trans (cuspDiskRadius_lt_one e he))
  refine ⟨d,hd,?_,hdr⟩
  by_contra hde
  have hed:e≤d:=le_of_not_gt hde
  by_cases h:e=d
  · rw [h,hdr] at hre
    exact lt_irrefl r hre
  · have hrad:=cuspDiskRadius_strictMono he (lt_of_le_of_ne hed h)
    rw [hdr] at hrad
    exact lt_asymm hre hrad

end WP.V5.Spectral.CuspDepthTransition
