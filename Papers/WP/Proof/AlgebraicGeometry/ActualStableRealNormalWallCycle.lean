import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalCodeStabilizer

/-! The raw cyclic sign of an oriented triple of boundary walls. -/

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



def cyclic (A B C : SL(2, ℝ)) : ℝ :=
  tau A * tau B * tau C * (tau (A * C * B) - tau (A * B * C))

theorem cyclic_rotate (A B C : SL(2, ℝ)) : cyclic B C A = cyclic A B C := by
  unfold cyclic
  rw [← tau_swap (B * C) A,← tau_swap (A * C) B,← mul_assoc A B C,mul_assoc B A C]
  ring

theorem cyclic_conj (A B C D : SL(2, ℝ)) :
    cyclic (D * A * D⁻¹) (D * B * D⁻¹) (D * C * D⁻¹) = cyclic A B C := by
  have h (X Y : SL(2, ℝ)) : D * X * D⁻¹ * (D * Y * D⁻¹) = D * (X * Y) * D⁻¹ := by group
  have ht (X : SL(2, ℝ)) : tau (D * X * D⁻¹) = tau X := by
    rw [tau_swap,inv_mul_cancel_left]
  simp only [cyclic,h,ht]

theorem cyclic_same {A B C X Y Z : SL(2, ℝ)}
    (h : same A X) (k : same B Y) (j : same C Z) : cyclic A B C = cyclic X Y Z := by
  rcases h with a|a <;> rcases k with b|b <;> rcases j with c|c <;>
    simp only [a,b,c,cyclic,tau_neg,neg_mul,mul_neg,neg_neg] <;> ring

theorem cyclic_pos {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    {P Q : SL(2, ℝ)} (hp : aligned P) (hq : aligned Q)
    {s t : ℝ} (hs : balanced P s) (ht : balanced Q t) :
    0 < cyclic (diagonal (-x)) (peripheral P y) (peripheral Q z) ↔ s < t := by
  have hh : 0 < tau (diagonal (-x)) := by
    rw [tau,← Matrix.trace_fin_two,trace_diagonal]
    exact mul_pos (by norm_num) (cosh_pos _)
  have hd : exp (-x / 2) - (exp (-x / 2))⁻¹ < 0 := by
    rw [← exp_neg,sub_neg,exp_lt_exp]
    linarith
  have h (R : SL(2, ℝ)) (r : ℝ) : 0 < tau (peripheral R r) := by
    rw [peripheral_trace]
    exact mul_pos (by norm_num) (cosh_pos _)
  rw [cyclic,mul_pos_iff_of_pos_left (mul_pos (mul_pos hh (h _ _)) (h _ _)),
    comm_diagonal,← neg_mul_neg,mul_pos_iff_of_pos_left (neg_pos.mpr hd),neg_pos,
    balanced_entry hs,balanced_entry ht]
  have he (a b c d : ℝ) : -(a * c) * d - c * -(b * d) = (b - a) * (c * d) := by ring
  rw [he,← neg_pos,← neg_mul,
    mul_pos_iff_of_pos_right (mul_pos (peripheral_col_pos hq hz) (peripheral_col_pos hp hy)),
    neg_pos,
    sub_neg,sq_lt_sq₀ (Real.exp_pos _).le (Real.exp_pos _).le,Real.exp_lt_exp]

end OrderTrace

end WP.Geometry.HyperbolicGaps.Normal
