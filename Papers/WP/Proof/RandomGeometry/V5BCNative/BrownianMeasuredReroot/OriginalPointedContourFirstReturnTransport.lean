import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourFirstReturn

/-! Transport the exact first-return order by an isomorphism that
preserves the original rotation and its decreasing dart predicate. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

open Equiv.Perm

universe u v
variable {A : Type u} {B : Type v} [Finite A] [Finite B]
  (e : A ≃ B) (R : Equiv.Perm A) (S : Equiv.Perm B)
  (P : A → Prop) (Q : B → Prop) [DecidablePred P] [DecidablePred Q]

/-- The actual dart equivalence restricted to the transported subset. -/
def transportReturnDart (hLabel : ∀ a, P a ↔ Q (e a)) : Subtype P ≃ Subtype Q where
  toFun a := ⟨e a.val,(hLabel a.val).mp a.property⟩
  invFun a := ⟨e.symm a.val,(hLabel (e.symm a.val)).mpr (by simpa using a.property)⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.val)
  right_inv a := Subtype.ext (e.apply_symm_apply a.val)

/-- A rotation-preserving dart relabeling retains the first positive
return, including its exact stopping rank among increasing incidences. -/
theorem firstReturnPerm_comm_transport
    (hRotate : Function.Semiconj e R S) (hLabel : ∀ a, P a ↔ Q (e a)) (a : Subtype P) :
    transportReturnDart e P Q hLabel (firstReturnPerm R P a) =
      firstReturnPerm S Q (transportReturnDart e P Q hLabel a) := by
  let T := transportReturnDart e P Q hLabel
  obtain ⟨k,hk,hHit,hBefore⟩ := firstReturnPerm_exists_first R P a
  have hIteration (j : ℕ) (x : A) : e ((R^j) x) = (S^j) (e x) := by
    simpa only [Equiv.Perm.coe_pow] using hRotate.iterate_right j x
  symm
  apply firstReturnPerm_eq_of_first S Q (T a) (T (firstReturnPerm R P a)) k hk
  · change (S^k) (e a.val) = e (firstReturnPerm R P a).val
    rw [← hIteration,hHit]
  · intro j hj hj'
    change ¬ Q ((S^j) (e a.val))
    rw [← hIteration,← hLabel]
    exact hBefore j hj hj'

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
