import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalOrderPSL

/-! Read the circular order from three normal forms in a common frame. -/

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


theorem bracket_diagonal (x : ℝ) (B : SL(2, ℝ)) :
    bracket (diagonal x) B = (exp (x / 2) - (exp (x / 2))⁻¹) * (B 0 0 - B 1 1) := by
  simp [bracket,tau,diagonal_val,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem comm_diagonal (x : ℝ) (B C : SL(2, ℝ)) :
    tau (diagonal x * B * C) - tau (diagonal x * C * B) =
      (exp (x / 2) - (exp (x / 2))⁻¹) * (B 0 1 * C 1 0 - B 1 0 * C 0 1) := by
  simp [tau,diagonal_val,Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecMul,dotProduct]
  ring

theorem bracket_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {P : SL(2, ℝ)} (hP : aligned P) : 0 < bracket (diagonal x) (peripheral P y) := by
  rw [bracket_diagonal,← exp_neg]
  apply mul_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
  have hf : frameSeparation P < 0 := add_neg
    (mul_neg_of_pos_of_neg hP.1 hP.2.2.2) (mul_neg_of_neg_of_pos hP.2.1 hP.2.2.1)
  have he := mul_pos_of_neg_of_neg hf (Real.sinh_neg_iff.mpr (show -y / 2 < 0 by linarith))
  rw [peripheral,frameTranslation_val]
  change 0 < cosh (-y / 2) + frameSeparation P * sinh (-y / 2) -
    (cosh (-y / 2) - frameSeparation P * sinh (-y / 2))
  linarith

theorem balanced_entry {s : ℝ} {P : SL(2, ℝ)} (hs : balanced P s) (y : ℝ) :
    peripheral P y 0 1 = -(exp s ^ 2 * peripheral P y 1 0) := by
  obtain ⟨u,_,h,k⟩ := hs
  rw [div_eq_iff (Real.exp_ne_zero s)] at k
  rw [peripheral,frameTranslation_val]
  change -2 * P 0 0 * P 0 1 * sinh (-y / 2) =
    -(exp s ^ 2 * (2 * P 1 0 * P 1 1 * sinh (-y / 2)))
  rw [k]
  linear_combination 2 * exp s * P 1 1 * sinh (-y / 2) * h

theorem triple_pos {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    {P Q : SL(2, ℝ)} (hp : aligned P) (hq : aligned Q)
    {s t : ℝ} (hs : balanced P s) (ht : balanced Q t) :
    0 < triple (diagonal x) (peripheral P y) (peripheral Q z) ↔ s < t := by
  have hh : 0 < tau (diagonal x) := by
    rw [tau,diagonal_val]
    exact add_pos (Real.exp_pos _) (inv_pos.mpr (Real.exp_pos _))
  have hd : 0 < exp (x / 2) - (exp (x / 2))⁻¹ := by
    rw [← exp_neg,sub_pos,exp_lt_exp]
    linarith
  rw [triple, mul_pos_iff_of_pos_left (mul_pos (mul_pos hh (bracket_pos hx hy hp))
    (bracket_pos hx hz hq)), comm_diagonal, mul_pos_iff_of_pos_left hd, balanced_entry hs,
    balanced_entry ht]
  have he (a b c d : ℝ) : -(a * c) * d - c * -(b * d) = (b - a) * (c * d) := by ring
  rw [he, mul_pos_iff_of_pos_right (mul_pos (peripheral_col_pos hp hy) (peripheral_col_pos hq hz)),
    sub_pos,sq_lt_sq₀ (Real.exp_pos _).le (Real.exp_pos _).le,Real.exp_lt_exp]

end OrderTrace

end WP.Geometry.HyperbolicGaps.Normal
