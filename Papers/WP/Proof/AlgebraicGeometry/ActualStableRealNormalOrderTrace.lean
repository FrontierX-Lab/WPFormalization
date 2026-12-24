import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalUncrossed

/-! A conjugacy-invariant trace sign for three ordered boundary lines. -/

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


def bracket (A B : SL(2, ℝ)) := 2 * tau (A * B) - tau A * tau B

def triple (A B C : SL(2, ℝ)) :=
  tau A * bracket A B * bracket A C * (tau (A * B * C) - tau (A * C * B))

theorem tau_neg (A : SL(2, ℝ)) : tau (-A) = -tau A := by
  simp only [tau,Matrix.SpecialLinearGroup.coe_neg,Matrix.neg_apply, neg_add]

theorem tau_inv (A : SL(2, ℝ)) : tau A⁻¹ = tau A := by
  norm_num [tau, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, add_comm]

theorem first_neg (A B C : SL(2, ℝ)) : triple (-A) B C = triple A B C := by
  simp only [triple,bracket,neg_mul,tau_neg]
  ring

theorem second_neg (A B C : SL(2, ℝ)) : triple A (-B) C = triple A B C := by
  simp only [triple,bracket,mul_neg,neg_mul,tau_neg]
  ring

theorem swap (A B C : SL(2, ℝ)) : triple A C B = - triple A B C := by
  unfold triple
  ring

theorem third_neg (A B C : SL(2, ℝ)) : triple A B (-C) = triple A B C := by
  rw [swap,second_neg,swap,neg_neg]

theorem second_inv (A B C : SL(2, ℝ)) : triple A B⁻¹ C = triple A B C := by
  unfold triple bracket
  rw [tau_inv B,tau_inverse_mul A B C,tau_inverse A B,tau_inverse (A * C) B]
  ring

theorem third_inv (A B C : SL(2, ℝ)) : triple A B C⁻¹ = triple A B C := by
  rw [swap,second_inv,swap,neg_neg]

theorem first_inv (A B C : SL(2, ℝ)) : triple A⁻¹ B C = -triple A B C := by
  have ht (Y : SL(2, ℝ)) : tau (A⁻¹ * Y) = tau A * tau Y - tau (A * Y) := by
    rw [tau_swap,tau_inverse,tau_swap Y A]
  simp only [triple, bracket, mul_assoc, tau_inv, ht]
  rw [tau_swap B C]
  ring

theorem conjugate (A B C D : SL(2, ℝ)) :
    triple (D * A * D⁻¹) (D * B * D⁻¹) (D * C * D⁻¹) = triple A B C := by
  have h (X Y : SL(2, ℝ)) : D * X * D⁻¹ * (D * Y * D⁻¹) = D * (X * Y) * D⁻¹ := by group
  have ht (X : SL(2, ℝ)) : tau (D * X * D⁻¹) = tau X := by
    rw [tau_swap,inv_mul_cancel_left]
  simp only [triple,bracket,h,ht]

end OrderTrace

end WP.Geometry.HyperbolicGaps.Normal
