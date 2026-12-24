import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginNullKleinFanGeometry
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.PeripheralLengths

/-! A single actual orbit of positive contacts gives the exact original primitive width-one
folded triangles of the retained cusp. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BorderedWP.TraceCoordinates

namespace WP.V5.Brownian.BC

private theorem klein_ideal_unipotent_translate (x : ℝ) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (unipotent 1)) (finiteKleinIdeal x) =
      finiteKleinIdeal (x + 1) := by
  let L : SL(2, ℝ) := ⟨!![0,-1;1,-x],by norm_num [Matrix.det_fin_two]⟩
  have hL₀ : L 1 0 = 1 := rfl
  have hL₁ : L 1 1 = -x := rfl
  have hP : originKleinPole L = finiteKleinIdeal x := by
    rw [originPole_eq_finiteKleinIdeal L (by norm_num [hL₀]),hL₀,hL₁,div_one,neg_neg]
  have hp := originKleinPole_precompose (unipotent 1) L
  rw [hP] at hp
  let N := L * (unipotent 1)⁻¹
  have hN₀ : N 1 0 = 1 := by
    norm_num [N,L,unipotent,Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.SL2_inv_expl,Matrix.mul_apply,Fin.sum_univ_two]
  have hN₁ : N 1 1 = -(x + 1) := by
    norm_num [N,L,unipotent,Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.SL2_inv_expl,Matrix.mul_apply,Fin.sum_univ_two]
  rw [←hp,originPole_eq_finiteKleinIdeal N (by norm_num [hN₀]),hN₀,hN₁,div_one,neg_neg]

/-- In the true retained cusp frame its primitive action translates the finite ideal coordinate
by one, including the two signs of the actual SL lift. -/
theorem actual_retained_primitive_translates_ideal_width_one (Q f : SL(2, ℝ))
    (hQ : inFrame Q f = unipotent 1 ∨ inFrame Q f = -unipotent 1) (x : ℝ) :
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q)
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ f) (K (finiteKleinIdeal x)) =
      K (finiteKleinIdeal (x + 1)) := by
  intro K
  let R := inFrame Q f
  have hMul : f * Q = Q * R := by dsimp only [R,inFrame]; group
  have hX : finiteKleinIdeal x ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall,dist_zero_right,finiteKleinIdeal_norm]
  have hP : (QuotientGroup.mk R : PSL2) = QuotientGroup.mk (unipotent 1) := by
    change (QuotientGroup.mk (inFrame Q f) : PSL2) = QuotientGroup.mk (unipotent 1)
    rcases hQ with h | h
    · rw [h]
    · rw [h,projective_class_neg_eq]
  rw [←slKleinAction_mul_closed _ _ hX,hMul,slKleinAction_mul_closed _ _ hX,
    slKleinAction_eq_of_mk_eq_closed _ _ hP hX,klein_ideal_unipotent_translate]

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

set_option maxHeartbeats 1500000 in
-- Adjacent actual contacts cannot skip one period of the primitive cusp translation.
/-- When the genuine positive contacts are one orbit of the actual primitive, each finite point
of the null face lies on a true width-one folded triangle with its two physical sides mated. -/
theorem actual_origin_null_hull_width_one_fold_of_single_orbit (P Q : SL(2, ℝ)) (p f : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (hQ : inFrame Q f = unipotent 1 ∨ inFrame Q f = -unipotent 1)
    (r : ℝ) (hr : 0 < r) (q : ℂ) (hq : ‖q‖ < 1) :
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q)
    let v := K Complex.I
    let W := originKleinBoundaryWeight Γ P
    let X (u : ℂ) := r * (1 - (v * star u).re)
    let E := actualOriginNullContactAbscissas Γ P Q r
    (∀ a ∈ E, ∀ b ∈ E, ∃ z : ℤ, b = a + (z : ℝ)) →
    q ∈ convexHull ℝ {u : ℂ | ‖u‖ = 1 ∧ W u = X u} →
    ∃ a : ℝ, a ∈ E ∧ a + 1 ∈ E ∧
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (f : SL(2, ℝ))) (K (finiteKleinIdeal a)) =
        K (finiteKleinIdeal (a + 1)) ∧
      q ∈ convexHull ℝ ({K (finiteKleinIdeal a),K (finiteKleinIdeal (a + 1)),v} : Set ℂ) := by
  intro K v W X E hSingle hHull
  obtain ⟨a,b,ha,hb,hab,hAdj,hTri⟩ :=
    actual_origin_null_contact_hull_fan_cover Γ P Q p f hp hP hQ r hr q hq hHull
  obtain ⟨z,hz⟩ := hSingle a ha b hb
  have hzPosR : 0 < (z : ℝ) := by linarith only [hab,hz]
  have hzPos : 0 < z := Int.cast_pos.mp hzPosR
  have hOne : (1 : ℝ) ≤ (z : ℝ) := by
    exact_mod_cast (show (1 : ℤ) ≤ z by omega)
  have hRight : a + 1 ≤ b := by linarith only [hOne,hz]
  have hE : a + 1 ∈ E := by
    simpa only [Int.cast_one] using
      actual_origin_null_contact_abscissas_periodic Γ P Q p f hp hP hQ r a ha 1
  have hLeft : b ≤ a + 1 := by
    apply le_of_not_gt
    intro h
    exact hAdj (a+1) hE ⟨by linarith,h⟩
  have he : b = a + 1 := hLeft.antisymm hRight
  refine ⟨a,ha,hE,actual_retained_primitive_translates_ideal_width_one Q f hQ a,?_⟩
  rwa [he] at hTri

end WP.V5.Brownian.BC
