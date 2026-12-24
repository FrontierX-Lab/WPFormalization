import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingBeta
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSegment

/-! Integrable fibres for a weighted convolution and change of the second length. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set WP.V5.GenuineChildCut

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments

open Leading

theorem segment_fubini (n m : ℕ) {f : ℝ → ℝ} (hf : Measurable f)
    (hn : ∀ u, 0 ≤ f u) (hi : Integrable (fun u => M (n + m + 1) u * f u) pos) :
    Integrable (Function.uncurry (segment n m f)) (pos.prod pos) := by
  rw [integrable_prod_iff (segment_measurable n m hf).aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (segment_integral n m f hu).1
  refine hi.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [← (segment_integral n m f hu).2]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (Real.norm_of_nonneg (segment_pos n m f (hn u) ht)).symm

theorem segment_translate (n m : ℕ) (f : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ u, segment n m f u t ∂pos) = ∫ s, M n t * M m s * f (t + s) ∂pos := by
  let v := fun u : ℝ => M n t * M m (u-t) * f u
  let b := fun s : ℝ => s + t
  have hb : MeasurableEmbedding b :=
    (Homeomorph.addRight t).isClosedEmbedding.measurableEmbedding
  have hw : (fun u => segment n m f u t) = (Ici t).indicator v := by
    funext u
    simp only [segment,indicator,mem_Ici,v]
  have he : Ioi (0 : ℝ) ∩ Ici t = Ici t :=
    inter_eq_right.mpr fun _ h => ht.trans_le h
  have hs : b ⁻¹' Ici t = Ici 0 := by
    ext s
    simp [b]
  unfold pos
  rw [hw,setIntegral_indicator measurableSet_Ici,he]
  calc
    _ = ∫ u in Ici t, v u ∂Measure.map b volume :=
      by rw [show Measure.map b volume = volume from map_add_right_eq_self _ _]
    _ = ∫ s in b ⁻¹' Ici t, v (b s) := hb.setIntegral_map _ _
    _ = _ := by
      rw [hs,integral_Ici_eq_integral_Ioi]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s _
      simp only [v,b,add_sub_cancel_left,add_comm s t]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments
