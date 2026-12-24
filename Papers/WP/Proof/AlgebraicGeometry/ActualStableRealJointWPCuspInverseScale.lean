import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafFourIntegral

/-! Integrability of the reciprocal cusp scale in planar coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric Set InnerProductSpace Laplacian
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Physical.Liouville
namespace Puncture

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : ℂ → ℝ} {x : ℂ} {r : ℝ}

local notation "D" r:max => closedBall (0 : ℂ) r
local notation "S" r:max => sphere (0 : ℂ) r

variable {a : E} {s : ℝ} {u v : E × ℂ → ℝ}
local notation "K" => ball a s


open MeasureTheory Boundary

theorem inverse_scale :
    ∃ r > 0, IntegrableOn (fun z => (radialScale z)⁻¹) (ball (0 : ℂ) r) := by
  refine ⟨Real.exp (-1), Real.exp_pos _, ?_⟩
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
  let F := fun t : ℝ => t ^ (-2 : ℝ)
  have hf : IntegrableOn F (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one
  have hc := (integrableOn_image_iff_integrableOn_abs_deriv_smul
    (show MeasurableSet s from measurableSet_Ioo) hd hj F).mp (hf.mono_set hi)
  refine (integrableOn_fun_norm_addHaar (volume : Measure ℂ)
    (f := fun y => ((y * Real.log y) ^ 2)⁻¹)).mpr ?_
  refine hc.congr_fun ?_ measurableSet_Ioo
  intro x hx
  have hx' : 0 < x := hx.1
  have ht : 0 < t x := lt_trans zero_lt_one (hi (mem_image_of_mem t hx))
  simp only [d, F, Complex.finrank_real_complex, Nat.reduceSub, pow_one,
    smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr hx'), Real.rpow_neg ht.le, Real.rpow_two]
  have h : Real.log x ≠ 0 := (neg_pos.mp ht).ne
  unfold t
  field_simp

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
