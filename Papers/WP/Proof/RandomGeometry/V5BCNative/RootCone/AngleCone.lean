import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.ComponentDensity
import Papers.WP.Proof.RandomGeometry.V5BCNative.PrefixTV.SizeAtoms

noncomputable section
namespace WP.V5.Brownian.BC.RootCone
open Common Common.Followup MeasureTheory Set
open scoped ENNReal

/-- A stricter initial root cone; initial theta remains an external type,
not an extra coordinate of the stored trajectory. -/
def angleCone (φ : ℝ) : Set (ℝ × ℝ) := {ab | φ < ab.1+ab.2}

def coneFactor (θ φ : ℝ) : ℝ≥0∞ := ENNReal.ofReal (H φ / H θ)

theorem measurableSet_angleCone (φ : ℝ) : MeasurableSet (angleCone φ) :=
  measurableSet_lt measurable_const (measurable_fst.add measurable_snd)

theorem H_positive (θ : SpineType) : 0 < H θ.val := by
  rw [← legacy_H]
  exact WP.V5.BC.criticalH_pos θ.val θ.property

theorem coneFactor_pos (θ φ : SpineType) : 0 < coneFactor θ.val φ.val := by
  apply ENNReal.ofReal_pos.mpr
  exact div_pos (H_positive φ) (H_positive θ)

theorem oriented_cone_density (θ φ : SpineType) (hθφ : θ.val ≤ φ.val) (ab : ℝ × ℝ) :
    (angleCone φ.val).indicator
      (fun ab => ENNReal.ofReal (orientedSplitDensity θ.val ab.1 ab.2)) ab =
      coneFactor θ.val φ.val * ENNReal.ofReal (orientedSplitDensity φ.val ab.1 ab.2) := by
  classical
  have hθ := H_positive θ
  have hφ := H_positive φ
  by_cases hc : φ.val < ab.1+ab.2
  · rw [Set.indicator_of_mem (show ab ∈ angleCone φ.val from hc)]
    by_cases hrest : 0 ≤ ab.1 ∧ 0 ≤ ab.2 ∧ ab.1+ab.2 < Real.pi
    · have hdomφ : 0 ≤ ab.1 ∧ 0 ≤ ab.2 ∧ φ.val < ab.1+ab.2 ∧ ab.1+ab.2 < Real.pi :=
        ⟨hrest.1,hrest.2.1,hc,hrest.2.2⟩
      have hdomθ : 0 ≤ ab.1 ∧ 0 ≤ ab.2 ∧ θ.val < ab.1+ab.2 ∧ ab.1+ab.2 < Real.pi :=
        ⟨hrest.1,hrest.2.1,lt_of_le_of_lt hθφ hc,hrest.2.2⟩
      rw [orientedSplitDensity,ite_eq_left hdomθ,orientedSplitDensity,ite_eq_left hdomφ,
        coneFactor,← ENNReal.ofReal_mul (le_of_lt (div_pos hφ hθ))]
      congr 1
      field_simp [ne_of_gt hφ,ne_of_gt hθ]
    · have hnθ : ¬ (0 ≤ ab.1 ∧ 0 ≤ ab.2 ∧ θ.val < ab.1+ab.2 ∧ ab.1+ab.2 < Real.pi) :=
        fun h => hrest ⟨h.1,h.2.1,h.2.2.2⟩
      have hnφ : ¬ (0 ≤ ab.1 ∧ 0 ≤ ab.2 ∧ φ.val < ab.1+ab.2 ∧ ab.1+ab.2 < Real.pi) :=
        fun h => hrest ⟨h.1,h.2.1,h.2.2.2⟩
      simp only [orientedSplitDensity,ite_eq_right hnθ,ite_eq_right hnφ,ENNReal.ofReal_zero,mul_zero]
  · rw [Set.indicator_of_notMem (show ab ∉ angleCone φ.val from hc)]
    have hnφ : ¬ (0 ≤ ab.1 ∧ 0 ≤ ab.2 ∧ φ.val < ab.1+ab.2 ∧ ab.1+ab.2 < Real.pi) :=
      fun h => hc h.2.2.1
    simp only [orientedSplitDensity,ite_eq_right hnφ,ENNReal.ofReal_zero,mul_zero]

theorem splitAngleMeasure_restrict_cone (θ φ : SpineType) (hθφ : θ.val ≤ φ.val) :
    (splitAngleMeasure θ.val).restrict (angleCone φ.val) =
      coneFactor θ.val φ.val • splitAngleMeasure φ.val := by
  rw [splitAngleMeasure,restrict_withDensity (measurableSet_angleCone φ.val),
    ← withDensity_indicator (measurableSet_angleCone φ.val)]
  have he : (angleCone φ.val).indicator
      (fun ab : ℝ × ℝ => ENNReal.ofReal (orientedSplitDensity θ.val ab.1 ab.2)) =
      fun ab => coneFactor θ.val φ.val * ENNReal.ofReal (orientedSplitDensity φ.val ab.1 ab.2) :=
    funext (oriented_cone_density θ φ hθφ)
  rw [he]
  exact withDensity_smul _ (SpineSizeBounds.measurable_orientedSplitDensity_fixed φ.val)

end WP.V5.Brownian.BC.RootCone
