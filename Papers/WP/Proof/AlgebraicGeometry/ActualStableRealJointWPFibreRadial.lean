import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreCuff

/-! The collar estimate is integrable in the original punctured planar coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

open Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves
open scoped Real
namespace Boundary


open Metric

def radialCap (B : ℝ) (z : ℂ) := collarMajorant B (-Real.log ‖z‖) / ‖z‖ ^ 2

theorem radial_integrable (B : ℝ) :
    IntegrableOn (radialCap B) (ball (0 : ℂ) (Real.exp (-1))) := by
  let s := Ioo (0 : ℝ) (Real.exp (-1))
  let t := fun x : ℝ => -Real.log x
  let d := fun x : ℝ => -x⁻¹
  have hd (x) (hx : x ∈ s) : HasDerivWithinAt t (d x) s x :=
    (Real.hasDerivAt_log hx.1.ne').neg.hasDerivWithinAt
  have hj : InjOn t s := by
    intro x hx y hy h
    exact Real.log_injOn_pos hx.1 hy.1 (neg_injective h)
  have hi : t '' s ⊆ Ioi 1 := by
    rintro _ ⟨y,hy,rfl⟩
    have ht := (Real.log_lt_iff_lt_exp hy.1).mpr hy.2
    exact lt_neg.mpr ht
  have hc := (integrableOn_image_iff_integrableOn_abs_deriv_smul
    (show MeasurableSet s from measurableSet_Ioo) hd hj (collarMajorant B)).mp
      ((collar_majorant_integrable B).mono_set hi)
  refine (integrableOn_fun_norm_addHaar (volume : Measure ℂ)
    (f := fun y => collarMajorant B (t y) / y ^ 2)).mpr ?_
  refine hc.congr_fun ?_ measurableSet_Ioo
  intro x hx
  have hx' : 0 < x := hx.1
  simp only [d, Complex.finrank_real_complex, Nat.reduceSub, pow_one,
    smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr hx')]
  field_simp

end Boundary
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
