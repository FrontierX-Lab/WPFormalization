import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalOrderPassing

/-! A continuous test for the orientation of a single peripheral shift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Local WP.V5.Local.CoreCover WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.BorderedWP WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Stage1.FGCore WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicThin WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel.Axial
open WP.V5.Local.CoreEndsDictionary WP.V5.Spectral.QuotientConjugacyProof


namespace OrderTrace


open WP.Geometry.HyperbolicCollar
open Real



def directed (A B : SL(2, ℝ)) : ℝ :=
  tau B * (2 * (A * B * A : SL(2, ℝ)) 0 1 - (A * A * B : SL(2, ℝ)) 0 1 -
    (B * A * A : SL(2, ℝ)) 0 1)

theorem directed_same {A B A' B' : SL(2, ℝ)} (ha : same A A') (hb : same B B') :
    directed A B = directed A' B' := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    simp only [directed,neg_mul,mul_neg,neg_neg,tau_neg,Matrix.SpecialLinearGroup.coe_neg,
      Matrix.neg_apply] <;> ring

theorem directed_inv (A B : SL(2, ℝ)) : directed A B⁻¹ = -directed A B := by
  simp [directed, tau_inv, Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two,
    Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecMul,dotProduct]
  ring

theorem directed_frame (D B : SL(2, ℝ)) (x : ℝ) :
    directed (D * diagonal x * D⁻¹) (D * B * D⁻¹) =
      tau B * (exp (x / 2) - (exp (x / 2))⁻¹) ^ 2 *
        (D 0 1 ^ 2 * B 1 0 - D 0 0 ^ 2 * B 0 1) := by
  have he : tau (D * B * D⁻¹) = tau B := by
    rw [tau, ← Matrix.trace_fin_two, trace_conjugate, Matrix.trace_fin_two, tau]
  unfold directed
  rw [he]
  have h (A C : SL(2, ℝ)) : D * A * D⁻¹ * (D * C * D⁻¹) = D * (A * C) * D⁻¹ := by
    group
  simp only [h]
  simp [diagonal_val,Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two,
    Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecMul,dotProduct]
  ring

theorem directed_pos (D : SL(2, ℝ)) {x y : ℝ} (hx : 0 < |x|) (hy : 0 < y)
    {P : SL(2, ℝ)} (hp : aligned P) :
    0 < directed (D * diagonal x * D⁻¹) (D * peripheral P y * D⁻¹) := by
  obtain ⟨s,hs⟩ := exists_balanced hp
  have hh : exp (x / 2) ≠ (exp (x / 2))⁻¹ := by
    rw [← exp_neg,Ne,Real.exp_eq_exp]
    intro h
    exact (abs_pos.mp hx) (by linarith)
  rw [directed_frame,peripheral_trace,balanced_entry hs]
  apply mul_pos (mul_pos (mul_pos (by norm_num) (cosh_pos _)) (sq_pos_of_ne_zero
    (sub_ne_zero.mpr hh)))
  have h := peripheral_col_pos hp hy
  have hd := D.property
  rw [Matrix.det_fin_two] at hd
  rw [mul_neg, sub_neg_eq_add]
  by_cases h₀ : D 0 0 = 0
  · have h₁ : D 0 1 ≠ 0 := by intro he; simp [he,h₀] at hd
    rw [h₀,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero]
    exact mul_pos (sq_pos_of_ne_zero h₁) h
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) h.le)
    (mul_pos (sq_pos_of_ne_zero h₀) (by positivity))

end OrderTrace

end WP.Geometry.HyperbolicGaps.Normal
