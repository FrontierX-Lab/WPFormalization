import Papers.WP.Proof.AlgebraicGeometry.ActualBoundedPrincipalParts
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilPositiveDifference

/-! A uniform bound on the two-open difference equation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.BoundedPole

open WP.AlgebraicGeometry.CurveGenus PencilLift

private theorem remove {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
    (r : A →+* D) (s : B →+* D) (t : A)
    (hl : letI := r.toAlgebra; IsLocalization.Away t D)
    (d : ℕ) (h : ∀ k, d < k → ∀ a, ∃ b f, r t ^ k * s f = r (a + t * b))
    (z : D) : ∃ a f, r t ^ d * s f - r a = z := by
  let _ := r.toAlgebra
  obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj t z
  change z * r t ^ k = r a at ha
  have hu : IsUnit (r t) := IsLocalization.Away.algebraMap_isUnit t
  induction k generalizing a z with
  | zero =>
    rw [pow_zero, mul_one] at ha
    exact ⟨-a, 0, by rw [map_zero, mul_zero, map_neg, zero_sub, neg_neg, ha]⟩
  | succ k ih =>
    obtain ⟨b, f, hf⟩ := h (d + k + 1) (by omega) a
    have hw : (z - r t ^ d * s f) * r t ^ k = r (-b) := by
      apply hu.mul_left_cancel
      rw [mul_comm (r t) (_ * _), mul_assoc, ← pow_succ, sub_mul, ha]
      rw [show d + k + 1 = d + (k + 1) by omega, pow_add, map_add, map_mul] at hf
      rw [mul_right_comm, mul_assoc, ← mul_assoc, hf, map_neg]
      ring
    obtain ⟨c, g, hg⟩ := ih _ _ hw
    exact ⟨c, g + f, by rw [map_add, mul_add, add_sub_right_comm, hg, sub_add_cancel]⟩

variable {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
    [TopologicalSpace.NoetherianSpace X] [Module.Finite K (nativeStructureCohomology q 1)]

theorem difference_bound {U V : X.Opens} (hU : IsAffineOpen U) (hCover : U ⊔ V = ⊤)
    (t : Γ(X, U)) (hBasic : X.basicOpen t = U ⊓ V)
    (d : ℕ) (hd : 2 * Module.finrank K (nativeStructureCohomology q 1) + 1 ≤ d) :
    Difference t V d := by
  intro z
  exact remove (left U V) (right U V) t
    (hU.isLocalization_of_eq_basicOpen t (homOfLE inf_le_left) hBasic.symm)
    d (fun k hk => prescribed q U V hCover t hBasic k (by omega)) z

end WP.AlgebraicGeometry.MarkedCurves.BoundedPole
