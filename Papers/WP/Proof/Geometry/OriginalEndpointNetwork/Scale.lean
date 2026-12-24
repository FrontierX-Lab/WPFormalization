import Papers.WP.Proof.External.ShortFillingGeometry
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

noncomputable section
namespace WP.V5.Stage1.ActualEndpoint
open WP.External.ShortFillingGeometry

/-- Exact source normalization of the standard collar width. -/
theorem standard_width_eq_segmentScale (L : ℝ) (hL : 0 < L) :
    Real.arsinh (1/Real.sinh (L/2))=segmentScale L := by
  have hs : 0 < Real.sinh (L/4) := Real.sinh_pos_iff.mpr (by linarith)
  have hc : 0 < Real.cosh (L/4) := Real.cosh_pos _
  have hd : Real.sinh (L/2)=2*Real.sinh (L/4)*Real.cosh (L/4) := by
    rw [show L/2=2*(L/4) by ring,Real.sinh_two_mul]
  apply Real.sinh_injective
  rw [Real.sinh_arsinh]
  unfold segmentScale
  rw [Real.sinh_log (div_pos hc hs),inv_div,hd]
  have hid := Real.cosh_sq_sub_sinh_sq (L/4)
  field_simp
  nlinarith only [hid]

end WP.V5.Stage1.ActualEndpoint
