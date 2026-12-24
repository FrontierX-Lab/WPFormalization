import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinFoldedSites

/-! The original deck orbit gives one decoration on each ideal point of the Klein disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Stage1.CuspFourier

theorem originKleinPole_precompose (S M : SL(2,ℝ)) :
    originKleinPole (M*S⁻¹) =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (originKleinPole M) := by
  rw [originKleinPole_eq_actual_ideal_point, originKleinPole_eq_actual_ideal_point,
    mul_inv_rev,inv_inv]
  have hI : Complex.I ∈ Metric.closedBall (0:ℂ) 1 := by
    norm_num [Metric.mem_closedBall,dist_eq_norm]
  exact slKleinAction_mul_closed S M⁻¹ hI

/-- The decoration transforms by the reciprocal projective denominator, including
at the exact ideal points. Both sides refer to the same physical horocycle. -/
theorem originKleinDecoration_precompose (S M : SL(2,ℝ)) :
    kleinActionDenom (Matrix.SpecialLinearGroup.mapGL ℝ S) (originKleinPole M) *
      originKleinDecoration (M*S⁻¹) = 2 * originKleinDecoration M := by
  let B := M*S⁻¹
  let D (N : SL(2,ℝ)) := (N 1 0)^2+(N 1 1)^2
  have hD (N : SL(2,ℝ)) : D N ≠ 0 := by
    intro hh
    have hp := originKleinDecoration_pos N
    change 0 < 2/D N at hp
    rw [hh,div_zero] at hp
    exact (lt_irrefl 0) hp
  have hB0 : B 1 0 = M 1 0*S 1 1-M 1 1*S 1 0 := by
    dsimp only [B]
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
    ring
  have hB1 : B 1 1 = M 1 1*S 0 0-M 1 0*S 0 1 := by
    dsimp only [B]
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
    ring
  have he : kleinActionDenom (Matrix.SpecialLinearGroup.mapGL ℝ S) (originKleinPole M) *
      D M = 2 * D B := by
    have hg (i j : Fin 2) : Matrix.SpecialLinearGroup.mapGL ℝ S i j = S i j := rfl
    have hM := hD M
    dsimp only [D] at hM
    simp only [kleinActionDenom,originKleinPole,hg,D]
    rw [hB0,hB1]
    field_simp [hM]
    ring
  change kleinActionDenom (Matrix.SpecialLinearGroup.mapGL ℝ S) (originKleinPole M) *
    (2/D B) = 2*(2/D M)
  field_simp [hD M,hD B]
  linarith only [he]

/-- The same original origin weight on every actual ideal point. Points in
other labelled cusp orbits carry zero weight. -/
def originKleinBoundaryWeight (Δ : Subgroup SL(2,ℝ)) (A : SL(2,ℝ)) (q : ℂ) : ℝ := by
  classical
  exact if h : ∃ a : Δ, originKleinPole (A⁻¹*((a⁻¹:Δ):SL(2,ℝ))) = q then
    originKleinDecoration (A⁻¹*((((Classical.choose h)⁻¹ : Δ)):SL(2,ℝ))) else 0

theorem originKleinBoundaryWeight_at_site
    (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (A : SL(2,ℝ)) (p : Δ) (hp : p ∈ primitiveParabolics Δ)
    (hForm : inFrame A p = unipotent 1 ∨ inFrame A p = -unipotent 1) (a : Δ) :
    let M := A⁻¹*((a⁻¹:Δ):SL(2,ℝ))
    originKleinBoundaryWeight Δ A (originKleinPole M) = originKleinDecoration M := by
  intro M
  have h : ∃ b : Δ, originKleinPole (A⁻¹*((b⁻¹:Δ):SL(2,ℝ))) = originKleinPole M :=
    ⟨a,rfl⟩
  unfold originKleinBoundaryWeight
  rw [dite_eq_left h]
  exact originKleinDeckDecoration_eq_of_same_pole Δ A p hp hForm (Classical.choose h) a
    (Classical.choose_spec h)

theorem originKleinBoundaryWeight_off_sites
    (Δ : Subgroup SL(2,ℝ)) (A : SL(2,ℝ)) (q : ℂ)
    (h : ∀ a : Δ, originKleinPole (A⁻¹*((a⁻¹:Δ):SL(2,ℝ))) ≠ q) :
    originKleinBoundaryWeight Δ A q = 0 := by
  unfold originKleinBoundaryWeight
  exact dite_eq_right (by rintro ⟨a,ha⟩; exact h a ha)

private theorem originDeckFrame_shift
    (Δ : Subgroup SL(2,ℝ)) (A : SL(2,ℝ)) (a d : Δ) :
    A⁻¹*((a⁻¹:Δ):SL(2,ℝ))*(d:SL(2,ℝ))⁻¹ =
      A⁻¹*((((d*a)⁻¹:Δ)):SL(2,ℝ)) := by
  simp only [Subgroup.coe_inv,Subgroup.coe_mul,mul_inv_rev,mul_assoc]

private theorem slKleinAction_inj_closed (S : SL(2,ℝ)) {q r : ℂ}
    (hq : ‖q‖ ≤ 1) (hr : ‖r‖ ≤ 1)
    (h : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) q =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) r) : q = r := by
  have hq' : q ∈ Metric.closedBall (0:ℂ) 1 := by simpa using hq
  have hr' : r ∈ Metric.closedBall (0:ℂ) 1 := by simpa using hr
  have he := congrArg (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S⁻¹)) h
  rw [←slKleinAction_mul_closed _ _ hq',←slKleinAction_mul_closed _ _ hr',inv_mul_cancel,
    map_one,kleinAction_one_closed hq',kleinAction_one_closed hr'] at he
  exact he

/-- Original unit-cusp weights transform by the exact same Klein denominator
on all deck translates. An undecorated pole stays undecorated. -/
theorem originKleinBoundaryWeight_smul
    (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (A : SL(2,ℝ)) (p : Δ) (hp : p ∈ primitiveParabolics Δ)
    (hForm : inFrame A p = unipotent 1 ∨ inFrame A p = -unipotent 1)
    (d : Δ) (q : ℂ) (hq : ‖q‖ ≤ 1) :
    let g := Matrix.SpecialLinearGroup.mapGL ℝ (d:SL(2,ℝ))
    kleinActionDenom g q * originKleinBoundaryWeight Δ A (kleinAction g q) =
      2*originKleinBoundaryWeight Δ A q := by
  intro g
  let M (a : Δ) := A⁻¹*((a⁻¹:Δ):SL(2,ℝ))
  have hShift (a : Δ) : originKleinPole (M (d*a)) = kleinAction g (originKleinPole (M a)) := by
    rw [←originKleinPole_precompose,originDeckFrame_shift]
  have hWeight (a : Δ) : originKleinBoundaryWeight Δ A (originKleinPole (M a)) =
      originKleinDecoration (M a) := originKleinBoundaryWeight_at_site Δ A p hp hForm a
  by_cases h : ∃ a : Δ, originKleinPole (M a) = q
  · obtain ⟨a,rfl⟩ := h
    rw [←hShift,hWeight,hWeight]
    have hFrame : M (d*a) = M a*(d:SL(2,ℝ))⁻¹ := (originDeckFrame_shift Δ A a d).symm
    rw [hFrame]
    exact originKleinDecoration_precompose _ _
  · have hOff : ∀ a : Δ, originKleinPole (M a) ≠ q := fun a ha => h ⟨a,ha⟩
    have hOff' : ∀ a : Δ, originKleinPole (M a) ≠ kleinAction g q := by
      intro a ha
      have he : originKleinPole (M (d*(d⁻¹*a))) = kleinAction g q := by simpa using ha
      rw [hShift] at he
      exact hOff (d⁻¹*a) (slKleinAction_inj_closed _ (originKleinPole_norm _).le hq he)
    rw [originKleinBoundaryWeight_off_sites _ _ _ hOff,
      originKleinBoundaryWeight_off_sites _ _ _ hOff',mul_zero,mul_zero]

end WP.V5.Brownian.BC
