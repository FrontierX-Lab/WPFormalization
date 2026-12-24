import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualProjectedPlaneLimit
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.CLGAncestorWindowLocalization
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteSnakeTreeLabels

/-! Realize the existing measured tangent coupling predicate from the
original matched ancestor event on the normalized finite source. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open WP.V5.Brownian.TangentCoding

/-- The actual matched CLG ancestor event yields the measured tangent
source on the same unit snake and proper plane laws. The original finite
normalization and tree-label agreement come from the finite marginal. -/
theorem actual_CLGLocalizedPathPair_of_matched_ancestor_event
    (Q : Measure (LifetimeLabelPaths × NonnegativeProperPlanePaths)) [IsProbabilityMeasure Q]
    (μP : Measure NonnegativeProperPlanePaths)
    (hFinite : Q.map Prod.fst = normalizedFiniteSnakeLaw.toMeasure) (hPlane : Q.map Prod.snd = μP)
    (r Λ ε : ℝ≥0) (hr : 0 < r) (hΛ : 0 < (Λ : ℝ))
    {a b A B H : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ (Λ : ℝ) ^ 4)
    (haMid : a ≤ (Λ : ℝ) ^ 4 / 2) (hMidb : (Λ : ℝ) ^ 4 / 2 ≤ b)
    (hA : 0 ≤ A) (hAB : A ≤ B) (hBH : B ≤ H)
    (F : Set (LifetimeLabelPaths × NonnegativeProperPlanePaths)) (hMass : 1 - (ε : ℝ≥0∞) ≤ Q F)
    (hEvent :
      let T := (Λ : ℝ) ^ 4
      let e (w : LifetimeLabelPaths × NonnegativeProperPlanePaths) := scaledRadialLifetime Λ w.1.1
      let z (w : LifetimeLabelPaths × NonnegativeProperPlanePaths) := scaledFiniteSnakeLabels Λ w.1.2
      let X (w : LifetimeLabelPaths × NonnegativeProperPlanePaths) := w.2.val.val.1
      let Z (w : LifetimeLabelPaths × NonnegativeProperPlanePaths) := w.2.val.val.2
      ∀ w ∈ F, X w 0 = 0 ∧ Z w 0 = 0 ∧ Tendsto (X w) atBot atTop ∧ Tendsto (X w) atTop atTop ∧
        (∀ s t, planeTreeSame (X w) s t → Z w s = Z w t) ∧
        (∀ t ∈ finiteEndWindows T a b, e w t = X w (tangentTime T a t)) ∧
        sInf (e w '' Icc a b) = sInf (X w '' (Iic (b - T) ∪ Ici a)) ∧
        H < sInf (X w '' (Iic (b - T) ∪ Ici a)) ∧
        (∀ t ∈ finiteEndWindows T a b, z w t = Z w (tangentTime T a t)) ∧
        (∃ x ∈ Icc 0 A, Z w (planeAncestorRight (X w) x) ≤ -10 * (r : ℝ)) ∧
        (∃ x ∈ Icc A B, Z w (planeAncestorRight (X w) x) ≤ -10 * (r : ℝ)) ∧
        (∃ x ∈ Icc B H, Z w (planeAncestorRight (X w) x) ≤ -10 * (r : ℝ))) :
    CLGLocalizedPathPair normalizedFiniteSnakeLaw.toMeasure μP r Λ hΛ ε := by
  let T := (Λ : ℝ) ^ 4
  have hT : 0 < T := pow_pos hΛ 4
  let scale (p : LifetimeLabelPaths) : LifetimeLabelPaths :=
    (scaledRadialLifetime Λ p.1, scaledFiniteSnakeLabels Λ p.2)
  let f := scale ∘ (Prod.fst : LifetimeLabelPaths × NonnegativeProperPlanePaths → LifetimeLabelPaths)
  let ν := scaledExcursionRadialBridgeLaw Λ
  let μ := (finiteSnakeLifetimeLabelLaw hT.le ν).toMeasure
  have hScale : Measurable scale := ((measurable_scaledRadialLifetime Λ).comp measurable_fst).prodMk
    ((measurable_scaledFiniteSnakeLabels Λ).comp measurable_snd)
  have hf : Measurable f := hScale.comp measurable_fst
  have hLaw : Q.map f = μ := by
    rw [← Measure.map_map hScale measurable_fst, hFinite]
    exact normalizedFiniteSnakeLaw_dilation Λ hΛ
  have hLifeNonnegative : ∀ᵐ p : LifetimeLabelPaths ∂μ, ∀ t ∈ Icc 0 T, 0 ≤ p.1 t := by
    have hLifetime : μ.fst = ν.toMeasure := Measure.fst_compProd _ _
    have hValid : ∀ᵐ e : C(ℝ, ℝ) ∂μ.fst, ∀ t ∈ Icc 0 T, 0 ≤ e t := by
      rw [hLifetime]
      exact (ae_holder_scaledExcursionRadialBridgeLaw Λ hΛ).mono fun _ h => h.1
    exact ae_of_ae_map measurable_fst.aemeasurable hValid
  let Good (p : LifetimeLabelPaths) : Prop :=
    (∀ t ∈ Icc 0 T, 0 ≤ p.1 t) ∧ p.1 0 = 0 ∧ p.1 T = 0 ∧ p.2 0 = 0 ∧
      ∀ s t : Icc 0 T, finiteTreeSame T p.1 s t → p.2 s = p.2 t
  have hGood : ∀ᵐ p ∂Q.map f, Good p := by
    rw [hLaw]
    filter_upwards [hLifeNonnegative, scaledFiniteSnakeLaw_ae_root_coordinates Λ hΛ,
      scaledFiniteSnakeLaw_ae_treeLabels Λ hΛ] with p hNonnegative hRoot hTree
    exact ⟨hNonnegative, hRoot.1, hRoot.2.1, hRoot.2.2.1, hTree⟩
  have hGoodQ := ae_of_ae_map hf.aemeasurable hGood
  let F' := {w | w ∈ F ∧ Good (f w)}
  have hEq : F' =ᵐ[Q] F := by
    filter_upwards [hGoodQ] with w hw
    exact propext ⟨fun h => h.1, fun h => ⟨h, hw⟩⟩
  have hMass' : 1 - (ε : ℝ≥0∞) ≤ Q F' := (measure_congr hEq).symm ▸ hMass
  refine ⟨Q, inferInstance, hFinite, hPlane, a, b, ha, hab, hb, hMass'.trans (measure_mono ?_)⟩
  intro w hw
  obtain ⟨hN, he0, heT, hz0, hTree⟩ := (show Good (f w) from hw.2)
  obtain ⟨hX0, hZ0, hBot, hTop, hPlaneTree, hLife, hMiddle, hHigh, hLabel, hLow₁, hLow₂, hLow₃⟩ :=
    hEvent w hw.1
  have hCLG := clgChainLocalization_of_matched_ancestor_event hT ha hab hb haMid hMidb hA hAB hBH
    (f w).1 (f w).2 w.2.val.val.1 w.2.val.val.2 he0 heT hz0 w.2.property hX0 hZ0 hBot hTop
    hTree hPlaneTree hLife hMiddle hHigh hLabel r hr hLow₁ hLow₂ hLow₃
  exact ⟨hN, hX0, hLife, hMiddle, hLabel, hCLG⟩

end WP.V5.Brownian.BC.WPQStarClassCoupling
