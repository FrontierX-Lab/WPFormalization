import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualOriginalEndPointContinuity

/-! The original moving compact band tests the pole and the reduced resolvent. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped MatrixGroups UpperHalfPlane NNReal ComplexConjugate ENNReal Topology

namespace WP.V5.Spectral.SchulzeExact

private def originalEndWindowCoordinates (S : Set ℝ≥0)
    (y : S × (ℝ × ℝ)) : ℝ≥0 × (ℝ × ℝ) := (y.1.val,y.2)

/-- The original physical band point map restricted to a compact waist window. -/
def actualOriginalEndWindowPoint (S : Set ℝ≥0) (j : Fin 3) : S × (ℝ × ℝ) → ℍ :=
  (fun y : ℝ≥0 × (ℝ × ℝ) => actualOriginalEndPoint y.1 j y.2) ∘ originalEndWindowCoordinates S

private theorem continuousOn_original_end_window_composition
    {X : Type*} [TopologicalSpace X] (S : Set ℝ≥0) (a b : ℝ) (ha : 0 < a)
    (f : ℝ≥0 × (ℝ × ℝ) → X) (hf : ContinuousOn f {y | 0 < y.2.1}) :
    ContinuousOn (f ∘ originalEndWindowCoordinates S) (univ ×ˢ (Icc a b ×ˢ Icc 0 1)) := by
  have hq₁ : Continuous (fun y : S × (ℝ × ℝ) => y.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hq : Continuous (originalEndWindowCoordinates S) := hq₁.prodMk continuous_snd
  have hqRange : MapsTo (originalEndWindowCoordinates S)
      (univ ×ˢ (Icc a b ×ˢ Icc 0 1)) {y : ℝ≥0 × (ℝ × ℝ) | 0 < y.2.1} :=
    fun _ hy => ha.trans_le hy.2.1.1
  exact hf.comp hq.continuousOn hqRange

/-- Restricting the original waist to a subtype preserves the true retained point map. -/
theorem continuousOn_actual_original_end_window_point
    (S : Set ℝ≥0) (j : Fin 3) (a b : ℝ) (ha : 0 < a) :
    ContinuousOn (actualOriginalEndWindowPoint S j) (univ ×ˢ (Icc a b ×ˢ Icc 0 1)) :=
  continuousOn_original_end_window_composition S a b ha
    (fun y => actualOriginalEndPoint y.1 j y.2) (continuousOn_actual_original_end_point_retained j)

/-- At each waist the physical point map is measurable on the full band plane. -/
theorem measurable_actual_original_end_window_point (S : Set ℝ≥0) (j : Fin 3) (s : S) :
    Measurable (fun x => actualOriginalEndWindowPoint S j (s,x)) := by
  change Measurable (actualOriginalEndPoint s.val j)
  exact measurable_actual_original_end_point s.val j

end WP.V5.Spectral.SchulzeExact
