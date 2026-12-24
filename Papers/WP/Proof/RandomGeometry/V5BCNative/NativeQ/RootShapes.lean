import Papers.WP.Proof.RandomGeometry.V5BCNative.NativeQ.Cells

/-! Exact native q shape fibers, retaining all marks. The fixed actual nil
single-red patch gives strictly positive q mass whenever its raw mass is
finite. No identification with a published law is assumed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.NativeQ
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot StarFactor

theorem rootPatchQ_shape_mass (p : PatchShape) :
    rootPatchQ {d | d.1 = p} = (biasedRootPatchMeasure univ)⁻¹ *
      (ENNReal.ofReal (rootBias p) * (patchWeight p * patchAngularVolume p)) := by
  rw [rootPatchQ,Measure.smul_apply,smul_eq_mul,biasedRootPatchMeasure_shape_mass]

theorem rootDecorationQ_shape_mass (p : PatchShape) :
    rootDecorationQ {d | d.1 = p} = rootPatchQ {d | d.1 = p} := by
  rw [← rootDecorationQ_forget,Measure.map_apply measurable_forgetRootMark (measurableSet_patchShape p)]
  rfl

theorem measurableSet_decorationShape (p : PatchShape) :
    MeasurableSet {d : RootDecoration | d.1 = p} := by
  have hm : Measurable (fun d : RootDecoration => d.1) := by
    apply WP.V5.BC.measurable_sigma_sections
    intro r
    exact measurable_const
  exact hm (measurableSet_singleton p)

theorem rootDecorationQ_trivial_red_shape_pos (ht : biasedRootPatchMeasure univ ≠ ∞)
    (r : LeafIndex .nil) :
    0 < rootDecorationQ {d | d.1 = (⟨.nil,some r⟩ : PatchShape)} := by
  rw [rootDecorationQ_shape_mass,rootPatchQ,Measure.smul_apply,smul_eq_mul]
  apply bot_lt_iff_ne_bot.mpr
  exact mul_ne_zero (ENNReal.inv_ne_zero.mpr ht) (ne_of_gt (trivial_red_shape_mass_pos r))

end WP.V5.Brownian.BC.NativeQ
