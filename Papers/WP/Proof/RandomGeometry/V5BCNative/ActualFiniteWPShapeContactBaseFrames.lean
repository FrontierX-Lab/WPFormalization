import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeCompleteCuffPairing
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNSideContactCoefficients

/-! Move each original crossed cuff tile's physical row to the exact lifted
wall frame in the corresponding untranslated quotient triangle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.CutTree
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicModel.Axial.Classification

namespace WP.V5.Brownian.BC

private theorem finite_ideal_real_coordinate (x : ℝ) :
    (finiteKleinIdeal x).re / (1 - (finiteKleinIdeal x).im) = x := by
  have hD : 0 < 1 + x^2 := by positivity
  simp only [finiteKleinIdeal]
  field_simp [hD.ne']
  ring

/-- An actual ideal pole in a positively normalized lifted wall frame has its exact finite row. -/
theorem actual_origin_axial_frame_finite_row (M Q : SL(2, ℝ)) (p : ℝ)
    (h : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) (finiteKleinIdeal p) =
      originKleinPole M) :
    (M*Q) 1 0 ≠ 0 ∧ actualOriginCuspRowPosition (M*Q) = p := by
  have hP : originKleinPole (M*Q) = finiteKleinIdeal p := by
    have hI := originKleinPole_precompose Q⁻¹ M
    rw [inv_inv] at hI
    have hDisk : finiteKleinIdeal p ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff,finiteKleinIdeal_norm]
    rw [hI,←h,map_inv,kleinAction_inv_closedDisk _ hDisk]
  have hM : (M*Q) 1 0 ≠ 0 := by
    intro hz
    have hD := (M*Q).det_coe
    rw [Matrix.det_fin_two,hz,mul_zero,sub_zero] at hD
    have hNe : (M*Q) 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hD
    have hI : originKleinPole (M*Q) = Complex.I := by
      apply Complex.ext <;>
        simp only [originKleinPole,hz,Complex.I_re,Complex.I_im,mul_zero,zero_mul,
          zero_div,zero_pow (by norm_num : (2 : ℕ) ≠ 0),sub_zero,zero_add,
          div_self (pow_ne_zero 2 hNe)]
    exact finiteKleinIdeal_ne_infty p (hP.symm.trans hI)
  refine ⟨hM,?_⟩
  change -((M*Q) 1 1 / (M*Q) 1 0) = p
  rw [originPole_eq_finiteKleinIdeal _ hM] at hP
  have hr := congrArg (fun z : ℂ => z.re / (1-z.im)) hP
  simpa only [finite_ideal_real_coordinate] using hr

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

/-- The exact contact frame in the quotient triangle is the inverse actual tile
translate of the original marked cuff frame. Its row is the original physical pole. -/
theorem actual_origin_contact_frame_finite_row
    (t : ActualOriginLiftedFanCell S i) (j : Fin 3) (V M : SL(2, ℝ)) (p : ℝ)
    (hPole : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ V) (finiteKleinIdeal p) =
      actualOriginLiftedFanVertex S i t j)
    (hM : originKleinPole M = actualOriginQuotientFanVertex S i t.1 j) :
    let B := (t.2 : SL(2, ℝ))⁻¹ * V
    (M*B) 1 0 ≠ 0 ∧ actualOriginCuspRowPosition (M*B) = p := by
  intro B
  apply actual_origin_axial_frame_finite_row M B p
  have hp : finiteKleinIdeal p ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff,finiteKleinIdeal_norm]
  have hM' : originKleinPole M ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff,originKleinPole_norm]
  have hEq := actual_origin_lifted_fan_vertex_eq_deck S i t.1 t.2 j
  have he : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ V) (finiteKleinIdeal p) =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (t.2 : SL(2, ℝ))) (originKleinPole M) :=
    hPole.trans (hEq.trans (congrArg _ hM.symm))
  rw [show B = (t.2 : SL(2, ℝ))⁻¹ * V from rfl,slKleinAction_mul_closed _ _ hp,he,
    map_inv,kleinAction_inv_closedDisk _ hM']

/-- This same frame positively normalizes the literal translated marked primitive cuff word. -/
theorem actual_origin_contact_frame_marked_word
    (t : ActualOriginLiftedFanCell S i) (V : SL(2, ℝ)) (ℓ : ℝ) (a : Deck Δ)
    (hV : project (V * diagonal ℓ * V⁻¹) = (a : PSL2)) :
    let B := (t.2 : SL(2, ℝ))⁻¹ * V
    project (B * diagonal ℓ * B⁻¹) =
      ((S.lift.equivalence (t.2⁻¹) * a * S.lift.equivalence t.2 : Deck Δ) : PSL2) := by
  intro B
  have hB : B * diagonal ℓ * B⁻¹ =
      (t.2 : SL(2, ℝ))⁻¹ * (V * diagonal ℓ * V⁻¹) * (t.2 : SL(2, ℝ)) := by
    dsimp [B]
    group
  rw [hB,project.map_mul,project.map_mul,hV,Subgroup.coe_mul,Subgroup.coe_mul]
  change (QuotientGroup.mk ((t.2 : SL(2, ℝ))⁻¹) : PSL2) * (a : PSL2) *
      QuotientGroup.mk (t.2 : SL(2, ℝ)) = _
  rw [←Subgroup.coe_inv,S.lift.projects (t.2⁻¹),S.lift.projects]

/-- No ideal corner of a true tile lies at the marked cuff's axial endpoint zero. -/
theorem actual_origin_contact_frame_pole_ne_zero
    (γ : S.lift.group) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (t : ActualOriginLiftedFanCell S i) (j : Fin 3) (p : ℝ)
    (hPole : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ
      (conjugator (γ : SL(2, ℝ)) hγ)) (finiteKleinIdeal p) =
        actualOriginLiftedFanVertex S i t j) : p ≠ 0 := by
  intro hp
  subst p
  have hEnds := (actual_origin_axial_conjugator_endpoints (γ : SL(2, ℝ)) hγ).2
  rw [hPole] at hEnds
  exact actual_origin_axial_deck_does_not_fix_fan_corner S i γ hγ t j hEnds

/-- Two representative words of the same original lifted wall give the
same oriented conjugate of the literal primitive cuff word. -/
theorem actual_origin_same_lifted_wall_marked_word (a : PSLAxis Δ) (g d : Deck Δ)
    (h : orderedLiftedWall Δ (fun _ : Fin 1 => a) 0 g =
      orderedLiftedWall Δ (fun _ : Fin 1 => a) 0 d) :
    g * a.deck * g⁻¹ = d * a.deck * d⁻¹ := by
  obtain ⟨k,hP⟩ := (orderedLiftedWall_eq_same_label_iff Δ (fun _ : Fin 1 => a) 0 g d).mp h
  change a.deck ^ k = d⁻¹ * g at hP
  let z := a.deck ^ k
  have hG : g = d * z := by
    rw [show z = d⁻¹ * g from hP]
    group
  have hComm : z * a.deck = a.deck * z := ((Commute.refl a.deck).zpow_left k).eq
  rw [hG]
  calc
    _ = d * (z * a.deck * z⁻¹) * d⁻¹ := by group
    _ = _ := by rw [hComm]; group

end WP.V5.Brownian.BC
