import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalTrace

/-! The character on the whole marked group is fixed by the three signed traces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.BasedCarrier
open WP.V5.Local.BorderedWP WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel.Axial.Classification

def synchronized (A B C D X Y : SL(2, ℝ)) : Prop :=
  tau X = tau Y ∧ tau (X * A) = tau (Y * C) ∧ tau (X * B) = tau (Y * D) ∧
    tau (X * A * B) = tau (Y * C * D)

variable {A B C D X Y : SL(2, ℝ)}

theorem synchronized.left (h : synchronized A B C D X Y) (ha : tau A = tau C) :
    synchronized A B C D (X * A) (Y * C) := by
  exact ⟨h.2.1, by rw [tau_square, tau_square, ha, h.1, h.2.1], h.2.2.2,
    by rw [tau_repeat, tau_repeat, ha, h.2.2.1, h.2.2.2]⟩

theorem synchronized.right (h : synchronized A B C D X Y)
    (ha : tau A = tau C) (hb : tau B = tau D) (hab : tau (A * B) = tau (C * D)) :
    synchronized A B C D (X * B) (Y * D) := by
  exact ⟨h.2.2.1, by rw [tau_ba, tau_ba Y C D, ha, hb, hab, h.1, h.2.1, h.2.2.1, h.2.2.2],
    by rw [tau_square, tau_square, hb, h.1, h.2.2.1],
    by rw [tau_bab, tau_bab, ha, hab, h.1, h.2.1, h.2.2.1]⟩

theorem synchronized.inverse (h : synchronized A B C D X Y)
    {U V : SL(2, ℝ)} (he : tau U = tau V)
    (h' : synchronized A B C D (X * U) (Y * V)) :
    synchronized A B C D (X * U⁻¹) (Y * V⁻¹) := by
  refine ⟨by rw [tau_inverse, tau_inverse, he, h.1, h'.1], ?_, ?_, ?_⟩
  · rw [tau_inverse_mul, tau_inverse_mul, he, h.2.1, h'.2.1]
  · rw [tau_inverse_mul, tau_inverse_mul, he, h.2.2.1, h'.2.2.1]
  rw [mul_assoc _ A B, mul_assoc _ C D, tau_inverse_mul, tau_inverse_mul,
    ← mul_assoc _ A B, ← mul_assoc _ A B, ← mul_assoc _ C D, ← mul_assoc _ C D,
    he, h.2.2.2, h'.2.2.2]

end WP.Geometry.HyperbolicGaps.Normal
