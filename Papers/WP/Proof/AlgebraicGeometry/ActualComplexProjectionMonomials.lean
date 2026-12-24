import Papers.WP.Proof.AlgebraicGeometry.ActualComplexTautologicalIndependence

/-! Only the product of the new cotangent with the correction matters for kappa. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.AtlasUnion

open Pieces

variable {n : ℕ}

def inserted (m : ℕ) (d : Fin n → ℕ) : Test (n + 1) :=
  fun _ _ k x => (k - x 0) ^ m * (x 0 ^ 2 * ∏ i : Fin n, x i.succ ^ d i)

theorem inserted_natural (m : ℕ) (d : Fin n → ℕ) : Natural (inserted m d) := by
  intro A B _ _ f k x
  simp only [inserted,map_mul,map_sub,map_pow,map_prod]

variable {B C : Type} [CommRing B] [CommRing C] (f : B →+* C) (p : Fin n → B)
  (q : Fin (n + 1) → C) (e : Fin n → C) (h₁ : ∀ i : Fin n, q i.succ = f (p i) + e i)
  (h₂ : ∀ i, q 0 * e i = 0)

include h₁ h₂

theorem remove_corrections (d : Fin n → ℕ) :
    q 0 * f (∏ i, p i ^ d i) = q 0 * ∏ i : Fin n, q i.succ ^ d i := by
  have hp (i : Fin n) (m : ℕ) : q 0 * f (p i) ^ m = q 0 * q i.succ ^ m := by
    induction m with
    | zero => rw [pow_zero,pow_zero]
    | succ m ih =>
      rw [pow_succ,pow_succ,← mul_assoc,← mul_assoc,ih,mul_right_comm,
        mul_right_comm _ _ (q i.succ)]
      have he : q 0 * f (p i) = q 0 * q i.succ := by rw [h₁,mul_add,h₂,add_zero]
      rw [he]
  rw [map_prod]
  simp_rw [map_pow]
  suffices ∀ s : Finset (Fin n), q 0 * ∏ i ∈ s, f (p i) ^ d i =
      q 0 * ∏ i ∈ s, q i.succ ^ d i from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,← mul_assoc,hp,mul_right_comm,ih,
      mul_right_comm,mul_assoc]

theorem projection_algebra (k : B) (l : C) (h : l = f k + q 0)
    (I : B →+ ℝ) (J : C →+ ℝ) (hs : ∀ x, J (q 0 ^ 2 * f x) = I (k * x))
    (m : ℕ) (d : Fin n → ℕ) :
    I (monomial (m + 1) d B k p) = J (inserted m d C l q) := by
  unfold monomial inserted
  rw [pow_succ',mul_assoc,← hs,map_mul f,map_pow f,h,add_sub_cancel_right,mul_left_comm]
  rw [sq (q 0),mul_assoc,remove_corrections f p q e h₁ h₂,← mul_assoc (q 0) (q 0)]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.AtlasUnion
