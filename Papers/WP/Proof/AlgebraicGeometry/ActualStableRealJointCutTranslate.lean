import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutMonomial

/-! The tail of a translated logarithmic moment is an explicit polynomial. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set WP.V5.GenuineChildCut

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments

def tail (n : ℕ) (a : ℝ) := ∑ k ∈ Finset.range (n+1),
  moment k 0 * (a ^ (n-k) * (n.choose k : ℝ))

theorem translate (n : ℕ) (a : ℝ) :
    moment n a = ∫ t in Ioi (-a), shift n a t := by
  let f := fun t : ℝ => t + -a
  have hf : MeasurableEmbedding f :=
    (Homeomorph.addRight (-a)).isClosedEmbedding.measurableEmbedding
  have hs : f ⁻¹' Ioi (-a) = Ioi 0 := by
    ext t
    simp only [mem_preimage, mem_Ioi, f]
    constructor <;> intro h <;> linarith
  calc
    _ = ∫ t in f ⁻¹' Ioi (-a), shift n a (f t) := by
      rw [hs]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      have h : (0 - f t) / 2 = (a - t) / 2 := by unfold f; ring
      simp only [shift, fourMarkedGapLogarithm, h, show f t + a = t by unfold f; ring]
    _ = ∫ t in Ioi (-a), shift n a t ∂Measure.map f volume :=
      (hf.setIntegral_map _ _).symm
    _ = _ := by rw [show Measure.map f volume = volume from map_add_right_eq_self _ _]

theorem split (n : ℕ) (a : ℝ) :
    moment n a = (∫ t in -a..0, shift n a t) + tail n a := by
  let c := fun k : ℕ => a ^ (n-k) * (n.choose k : ℝ)
  let f := fun (k : ℕ) (t : ℝ) => (t ^ k * fourMarkedGapLogarithm 0 t) * c k
  have hi (k : ℕ) (_ : k ∈ Finset.range (n+1)) :
      IntegrableOn (f k) (Ioi (0 : ℝ)) := (mono k 0).mul_const _
  have he : shift n a = fun t => ∑ k ∈ Finset.range (n+1), f k t := by
    funext t
    rw [shift,add_pow,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    unfold f c
    ring
  have hj : IntegrableOn (shift n a) (Ioi (0 : ℝ)) := by
    rw [he]
    exact integrable_finsetSum _ hi
  rw [translate, ← intervalIntegral.integral_interval_add_Ioi'
    ((shift_cont n a).intervalIntegrable (-a) 0) hj]
  congr 1
  rw [he, integral_finsetSum _ hi]
  apply Finset.sum_congr rfl
  intro k _
  exact integral_mul_const _ _

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments
