import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginRootedCubicCharts
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFoldedQuotientRadials
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginShearTransition

/-! The terminal and root folds of the original cubic quotient spell the
same primitive side pairing in their physical incoming triangle charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Stage1.CuspFourier
open WP.V5.Local.BorderedWP.TraceCoordinates

namespace WP.V5.Brownian.BC

private theorem unipotent_translate_ideal (x t : ℝ) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (unipotent t)) (finiteKleinIdeal x) =
      finiteKleinIdeal (x + t) := by
  let L : SL(2, ℝ) := ⟨!![0,-1;1,-x],by norm_num [Matrix.det_fin_two]⟩
  have hL₀ : L 1 0 = 1 := rfl
  have hL₁ : L 1 1 = -x := rfl
  have hP : originKleinPole L = finiteKleinIdeal x := by
    rw [originPole_eq_finiteKleinIdeal L (by norm_num [hL₀]),hL₀,hL₁,div_one,neg_neg]
  have hp := originKleinPole_precompose (unipotent t) L
  rw [hP] at hp
  let N := L * (unipotent t)⁻¹
  have hN₀ : N 1 0 = 1 := by
    norm_num [N,L,unipotent,Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.SL2_inv_expl,Matrix.mul_apply,Fin.sum_univ_two]
  have hN₁ : N 1 1 = -(x + t) := by
    norm_num [N,L,unipotent,Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.SL2_inv_expl,Matrix.mul_apply,Fin.sum_univ_two]
  rw [←hp,originPole_eq_finiteKleinIdeal N (by norm_num [hN₀]),hN₀,hN₁,div_one,neg_neg]

private theorem unipotent_commute (x y : ℝ) : Commute (unipotent x) (unipotent y) := by
  change unipotent x * unipotent y = unipotent y * unipotent x
  apply Subtype.ext
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [unipotent,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,add_comm]

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group

set_option maxHeartbeats 1100000 in
-- The comparison normalizes the dependent physical cusp row in both actual frames.
/-- In the standardized base-side chart of an original retained fold,
the actual marked primitive is the width-one translation in PSL. -/
theorem actual_origin_folded_primitive_psl_readout
    (h : ActualOriginGenericLabelledGeometry S) (t : ActualOriginNullFanCell S i) :
    let Q := actualOriginCyclicCornerFrame S i (.inr t) 0
    let f := S.atlas.generator (S.labels t.1)
    (QuotientGroup.mk (inFrame Q (f : SL(2, ℝ))) : PSL2) =
      QuotientGroup.mk (unipotent 1) := by
  intro Q f
  let F := S.atlas.scaling (S.labels t.1)
  let x := t.2.val.1
  let y := t.2.val.2
  let R := F * unipotent x
  let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ F)
  let J := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ R)
  let v := actualOriginQuotientFanVertex S i (.inr t)
  have hWidth : y = x+1 := actual_origin_retained_fan_pair_width_one S i h t
  have hJ (a : ℝ) : J (finiteKleinIdeal a) = K (finiteKleinIdeal (a+x)) := by
    dsimp only [J,R,K]
    rw [slKleinAction_mul_closed _ _ (by simpa using (finiteKleinIdeal_norm a).le),
      unipotent_translate_ideal]
  have hJI : J Complex.I = v 2 := by
    have hI : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (unipotent x)) Complex.I =
        Complex.I := by
      simpa only [inFrame,inv_one,one_mul,mul_one,map_one,
        kleinAction_one_closed (by simp : Complex.I ∈ closedBall (0 : ℂ) 1)] using
        WP.Geometry.HyperbolicDirichlet.framed_parabolic_klein_pole_fixed (1 : SL(2, ℝ))
          (unipotent x) x (Or.inl (by simp [inFrame]))
    change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (F*unipotent x)) Complex.I =
      K Complex.I
    rw [slKleinAction_mul_closed _ _ (by simp),hI]
  have hJ0 : J (finiteKleinIdeal 0) = v 0 := by rw [hJ,zero_add]; rfl
  have hJ1 : J (finiteKleinIdeal 1) = v 1 := by rw [hJ,add_comm 1,←hWidth]; rfl
  have hQ := actual_origin_cyclic_corner_frame_spec S i (.inr t) 0
  have hEq : R = Q ∨ R = -Q := actual_origin_ideal_three_point_frame_unique Q R
    (by exact hQ.2.2.trans hJI.symm) (by exact hQ.1.trans hJ0.symm)
    (by exact hQ.2.1.trans hJ1.symm)
  have hClass : (QuotientGroup.mk R : PSL2) = QuotientGroup.mk Q := by
    rcases hEq with he | he
    · rw [he]
    · rw [he,projective_class_neg_eq]
  have hF := atlas_generator_signed_frame Γ S.atlas (S.labels t.1)
  have hFR : (QuotientGroup.mk (inFrame F (f : SL(2, ℝ))) : PSL2) =
      QuotientGroup.mk (unipotent 1) := by
    rcases hF with he | he
    · rw [he]
    · rw [he,projective_class_neg_eq]
  have hConj : inFrame R (f : SL(2, ℝ)) =
      (unipotent x)⁻¹ * inFrame F (f : SL(2, ℝ)) * unipotent x := by
    dsimp only [R,inFrame]
    group
  have hSame : (QuotientGroup.mk (inFrame Q (f : SL(2, ℝ))) : PSL2) =
      QuotientGroup.mk (inFrame R (f : SL(2, ℝ))) := by
    simp only [inFrame,QuotientGroup.mk_mul,QuotientGroup.mk_inv,hClass]
  have hUnip :
      (unipotent x)⁻¹ * unipotent 1 * unipotent x = unipotent 1 := by
    rw [mul_assoc,(unipotent_commute 1 x).eq,←mul_assoc,inv_mul_cancel]
    simp
  rw [hSame,hConj,QuotientGroup.mk_mul,QuotientGroup.mk_mul,QuotientGroup.mk_inv,hFR,
    ←QuotientGroup.mk_inv,←QuotientGroup.mk_mul,←QuotientGroup.mk_mul,hUnip]

end WP.V5.Brownian.BC
