import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginKleinLabelledFaces
import Papers.WP.Proof.Geometry.KleinRadialNull
import Mathlib.Analysis.InnerProductSpace.Convex

/-! All original origin- or retained-cusp contact seams have zero original hyperbolic area. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups Topology
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan WP.Geometry.CenterFans
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource

namespace WP.V5.Brownian.BC

/-- The actual hyperbolic line across two distinct ideal poles has zero native area. -/
theorem actual_klein_ideal_contact_line_volume_zero (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hNe : a ≠ b) : volume {z : ℍ | orient a b (klein z) = 0} = 0 := by
  let c := (1/2 : ℝ) • (a + b)
  have hc : ‖c‖ < 1 := (norm_midpoint_lt_iff (ha.trans hb.symm)).mpr hNe |>.trans_eq ha
  let o := kleinHomeomorph.symm ⟨c,by simpa using hc⟩
  have ho : klein o = c := congrArg Subtype.val (kleinHomeomorph.apply_symm_apply _)
  have hA : a - klein o ≠ 0 := by
    rw [ho,sub_ne_zero]
    intro he
    exact hc.ne (he ▸ ha)
  apply measure_mono_null _ (volume_klein_radialLine o a hA)
  intro z hz
  change orient a b (klein z) = 0 at hz
  change klein z ∈ radialLine (klein o) a
  rw [ho]
  change (a-c).re * (klein z-c).im - (a-c).im * (klein z-c).re = 0
  simp only [c,Complex.sub_re,Complex.sub_im,Complex.smul_re,Complex.smul_im,
    Complex.add_re,Complex.add_im]
  simp only [orient,cross,Complex.sub_re,Complex.sub_im] at hz
  linear_combination -(1/2 : ℝ) * hz

/-- For original hyperbolic area, almost every point avoids every seam between distinct
actual labelled cusp poles, including all of their original deck translates. -/
theorem actual_labelled_cusp_contact_seams_ae {Γ : SurfaceGroup} {n : ℕ}
    (C : LabelledCuspGeometry Γ n) :
    let V (j : Fin n × C.lift.group) := originKleinPole
      ((C.atlas.scaling (C.labels j.1))⁻¹ * ((j.2⁻¹ : C.lift.group) : SL(2, ℝ)))
    ∀ᵐ z : ℍ ∂volume, ∀ i j, V i ≠ V j → orient (V i) (V j) (klein z) ≠ 0 := by
  intro V
  let _ : DiscreteTopology C.lift.group := C.discrete
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  by_cases hNe : V i ≠ V j
  · rw [ae_iff]
    apply measure_mono_null _ (actual_klein_ideal_contact_line_volume_zero _ _
      (originKleinPole_norm _) (originKleinPole_norm _) hNe)
    intro z hz
    change orient (V i) (V j) (klein z) = 0
    by_contra hzNe
    exact hz (fun _ => hzNe)
  · simp [hNe]

end WP.V5.Brownian.BC
