import Papers.WP.Proof.Spectral.CriticalMatching.FunnelSmoothFamily.LiteralCuspChoice
import Papers.WP.Proof.Spectral.CriticalMatching.CuspObservation.ActualAnnuli

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.FunnelSmoothFamily
open Set MeasureTheory WP.V5.Task2.CriticalMoving WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Spectral.ParabolicPairProof WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Stage1.CuspObservation

/-- All the NORMAL matrix/Fricke/discrete/free input data for the literal
family. The result contains no smooth quotient transport or trial estimate. -/
theorem literal_pair_normal_family_data :
    (∀ i j : Fin 2, ContDiffOn ℝ ⊤ (fun w : ℝ => parabolicA w i j) (Ioi 2)) ∧
    (∀ i j : Fin 2, ContDiffOn ℝ ⊤ (fun w : ℝ => parabolicB w i j) (Ioi 2)) ∧
    (∀ i j : Fin 2, ContDiffOn ℝ ⊤ (fun w : ℝ => firstCuspFrame w i j) (Ioi 2)) ∧
    (∀ i j : Fin 2, ContDiffOn ℝ ⊤ (fun w : ℝ => secondCuspFrame w i j) (Ioi 2)) ∧
    (∀ w : ℝ, 2<w →
      inFrame (firstCuspFrame w) (parabolicA w)=
        WP.Geometry.HyperbolicModel.Axial.AxisClassification.unipotent 1 ∧
      inFrame (secondCuspFrame w) (parabolicB w)=
        WP.Geometry.HyperbolicModel.Axial.AxisClassification.unipotent 1 ∧
      Matrix.trace (parabolicA w*parabolicB w).val < -2 ∧
      Function.Injective (sourceHom w) ∧
      DiscreteTopology (twoParabolicSLGroup w) ∧ IsCancelSMul (twoParabolicSLGroup w) ℍ) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j
    exact (sourceGenerator_entry_smooth true i j).contDiffOn
  · intro i j
    exact (sourceGenerator_entry_smooth false i j).contDiffOn
  · intro i j
    exact (firstCuspFrame_entry_smooth i j).mono (fun w h => lt_trans (by norm_num : (0:ℝ)<2) h)
  · intro i j
    exact (secondCuspFrame_entry_smooth i j).mono (fun w h => lt_trans (by norm_num : (0:ℝ)<2) h)
  · intro w hw
    refine ⟨firstCuspFrame_period_one w (by linarith),secondCuspFrame_period_one w (by linarith),
      ?_,sourceHom_injective w hw,twoParabolicSLGroup_discrete w hw,twoParabolicSLGroup_free w hw⟩
    rw [trace_A_partner]
    delta parabolicB
    norm_num [Matrix.trace_fin_two]
    nlinarith

/-- The actual physical area of the FIXED generator-indexed band is constant
across parameters. This is neither a changed measure nor a transported
trial function/metric-family assumption. -/
theorem originalA_annulus_constant_area (w : ℝ) (hw : 2<w) (e E : ℝ)
    (he : 0<e) (heE : e<E) (hE : E<1/4) :
    let := twoParabolicSLGroup_discrete w hw
    let := twoParabolicSLGroup_free w hw
    WP.V5.Task2.CriticalMoving.ActualPDE.surfaceArea (twoParabolicSLGroup w)
      (actualClosedCuspAnnulus (twoParabolicSLGroup w) (originalACusp w hw) e E)=
      ENNReal.ofReal (2*(Real.sinh E-Real.sinh e)) := by
  let := twoParabolicSLGroup_discrete w hw
  let := twoParabolicSLGroup_free w hw
  exact actualClosedCuspAnnulus_area _ _ e E he heE hE

/-- The fixed generator band is the ORIGINAL actual cusp strip in the
smooth period-one frame, independent of a choice of class representative. -/
theorem originalA_annulus_in_normalized_frame (w : ℝ) (hw : 2<w) (e E : ℝ)
    (he : 0<e) (heE : e<E) (hE : E<1/4) :
    let := twoParabolicSLGroup_discrete w hw
    let := twoParabolicSLGroup_free w hw
    actualClosedCuspAnnulus (twoParabolicSLGroup w) (originalACusp w hw) e E=
      actualCuspBand (twoParabolicSLGroup w) (originalAElement w) (firstCuspFrame w) 1
        (Or.inl (firstCuspFrame_period_one w (by linarith)))
        (cuspCutHeight 1 E) (cuspCutHeight 1 e) := by
  let := twoParabolicSLGroup_discrete w hw
  let := twoParabolicSLGroup_free w hw
  dsimp only
  change closure (cuspRegion (twoParabolicSLGroup w) E (originalAElement w)) \
    cuspRegion (twoParabolicSLGroup w) e (originalAElement w)=_
  exact closed_annulus_eq_actualCuspBand _ _ (originalA_primitive_parabolic w hw) _ _
    (Or.inl (firstCuspFrame_period_one w (by linarith))) (by norm_num) e E he heE hE

end WP.V5.Stage1.FunnelSmoothFamily
