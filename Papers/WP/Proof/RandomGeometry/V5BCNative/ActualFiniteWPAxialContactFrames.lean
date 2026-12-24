import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeContactBaseFrames
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPSideCutChambers

/-! The positive physical cuff frame and the ordered-contact frame describe
the same lifted primitive and the same actual cusp poles. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.CutTree WP.V5.Stage1.CuspFourier
open WP.V5.RootedHolonomy.PositiveFrame (project project_neg)
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicModel.Axial.Classification

namespace WP.V5.Brownian.BC

/-- A positive normalization of the actual primitive cuff gives its literal axis
range and its translation length also in the exact signed SL lift. -/
theorem actual_origin_wp_primitive_frame (Δ : SurfaceGroup) (a : PSLAxis Δ)
    (γ : SL(2, ℝ)) (hγ : 2 < |Matrix.trace γ.val|) (hWord : project γ = (a.deck : PSL2))
    (Q : SL(2, ℝ)) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hQ : project (Q * diagonal ℓ * Q⁻¹) = (a.deck : PSL2)) :
    traceLength γ = ℓ ∧ range a.axis = range (conjugateAxis Q) ∧
      project (conjugator γ hγ * diagonal ℓ * (conjugator γ hγ)⁻¹) = (a.deck : PSL2) := by
  let V := conjugator γ hγ
  have hLen : traceLength γ = ℓ := by
    rw [←translationLength_eq_traceLength γ hγ]
    change physicalLength (project γ) = ℓ
    rw [hWord,←hQ]
    change translationLength (Q * diagonal ℓ * Q⁻¹) = ℓ
    rw [translationLength_conjugate_diagonal,abs_of_pos hℓ]
  have hQtranslate (t : ℝ) : γ • conjugateAxis Q t = conjugateAxis Q (t + ℓ) := by
    change (project γ) • (Q • axis t) = (Q : SL(2, ℝ)) • axis (t + ℓ)
    rw [hWord,←hQ]
    change (Q * diagonal ℓ * Q⁻¹) • (Q • axis t) = Q • axis (t + ℓ)
    simp only [mul_smul,inv_smul_smul,diagonal_axis]
  have hNormal := WP.Geometry.HyperbolicModel.Axial.Uniqueness.range_axis_eq γ hγ
    (conjugateAxis Q) (isometry_conjugateAxis Q) ℓ hℓ hQtranslate
  have hActual := WP.Geometry.HyperbolicModel.Axial.Uniqueness.range_axis_eq γ hγ
    a.axis a.isometry a.period a.period_pos (fun t => by
      change (project γ) • a.axis t = _
      rw [hWord,a.translates])
  refine ⟨hLen,hActual.trans hNormal.symm,?_⟩
  have hV := conjugator_spec γ hγ
  rw [hLen] at hV
  rcases hV with h | h
  · exact (congrArg project h).symm.trans hWord
  · have he := congrArg project h
    rw [project_neg] at he
    exact he.symm.trans hWord

/-- The actual translated wall and the translated positive primitive frame
have the same axis. -/
theorem actual_origin_wp_translated_wall_frame (Δ : SurfaceGroup) (a : PSLAxis Δ)
    (g : Deck Δ) (D Q : SL(2, ℝ)) (hD : project D = (g : PSL2))
    (hA : range a.axis = range (conjugateAxis Q)) :
    (orderedLiftedWall Δ (fun _ : Fin 1 => a) 0 g).val = range (conjugateAxis (D * Q)) := by
  change (fun z : ℍ => (g : PSL2) • z) '' range a.axis = range (conjugateAxis (D * Q))
  rw [hA,←hD,←Set.range_comp]
  congr 1
  funext t
  change D • (Q • axis t) = (D * Q) • axis t
  rw [mul_smul]

/-- The exact finite coordinate of a physical cusp row gives back its true
ideal point in every positive axial frame. -/
theorem actual_origin_wp_axial_pole_readout (M B : SL(2, ℝ)) (h : (M * B) 1 0 ≠ 0) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B)
      (finiteKleinIdeal (actualOriginCuspRowPosition (M * B))) = originKleinPole M := by
  change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B)
    (finiteKleinIdeal (-((M * B) 1 1 / (M * B) 1 0))) = originKleinPole M
  rw [←originPole_eq_finiteKleinIdeal _ h]
  have he := originKleinPole_precompose B⁻¹ M
  rw [inv_inv] at he
  rw [he]
  have hDisk : originKleinPole M ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff,originKleinPole_norm]
  simpa only [map_inv,inv_inv] using kleinAction_inv_closedDisk
    ((Matrix.SpecialLinearGroup.mapGL ℝ B)⁻¹) hDisk

end WP.V5.Brownian.BC
