import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModuleTwoOpenCech
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Algebra.Module.Projective

/-! Removing a split contractible tail from a two-open section difference. -/
noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry

variable {R : Type} [CommRing R] {A B T : Type}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup T]
  [Module R A] [Module R B] [Module R T]

/-- The actual projection onto the complement of a split tail. -/
def actualSplitTailProjection (j : T →ₗ[R] A) (r : A →ₗ[R] T)
    (hr : Function.LeftInverse r j) : A →ₗ[R] r.ker :=
  (LinearMap.id - j.comp r).codRestrict r.ker (fun x => by
    change r (x - j (r x)) = 0
    rw [map_sub, hr, sub_self])

private theorem splitTailRemoved (j : T →ₗ[R] A) (r : A →ₗ[R] T)
    (hr : Function.LeftInverse r j) (x : A) :
    j (r x) + (actualSplitTailProjection j r hr x : A) = x := by
  change j (r x) + (x - j (r x)) = x
  abel

/-- The complementary projection fixes its own direct summand. -/
theorem actualSplitTailProjection_ker (j : T →ₗ[R] A) (r : A →ₗ[R] T)
    (hr : Function.LeftInverse r j) (x : r.ker) : actualSplitTailProjection j r hr x = x := by
  apply Subtype.ext
  change (x : A) - j (r x) = x
  rw [show r (x : A) = 0 from x.property, map_zero, sub_zero]

/-- The complementary projection annihilates the original split tail. -/
theorem actualSplitTailProjection_tail (j : T →ₗ[R] A) (r : A →ₗ[R] T)
    (hr : Function.LeftInverse r j) (x : T) : actualSplitTailProjection j r hr (j x) = 0 := by
  apply Subtype.ext
  change j x - j (r (j x)) = 0
  rw [hr, sub_self]

/-- The kernel of a projection off a split tail is the complementary
summand of the original module. -/
def actualSplitTailEquiv (j : T →ₗ[R] A) (r : A →ₗ[R] T)
    (hr : Function.LeftInverse r j) : A ≃ₗ[R] T × r.ker :=
  {
    toFun := fun x => (r x, actualSplitTailProjection j r hr x)
    invFun := fun x => j x.1 + x.2
    left_inv := splitTailRemoved j r hr
    right_inv := by
      rintro ⟨t, x⟩
      refine Prod.ext ?_ ?_
      · change r (j t + (x : A)) = t
        rw [map_add, hr, show r (x : A) = 0 from x.property, add_zero]
      · change actualSplitTailProjection j r hr (j t + (x : A)) = x
        rw [map_add, actualSplitTailProjection_tail, actualSplitTailProjection_ker, zero_add]
    map_add' := fun x y =>
      Prod.ext (r.map_add x y) ((actualSplitTailProjection j r hr).map_add x y)
    map_smul' := fun a x =>
      Prod.ext (r.map_smul a x) ((actualSplitTailProjection j r hr).map_smul a x)
  }

variable (d : A →ₗ[R] B)
  (j₀ : T →ₗ[R] A) (r₀ : A →ₗ[R] T) (h₀ : Function.LeftInverse r₀ j₀)
  (j₁ : T →ₗ[R] B) (r₁ : B →ₗ[R] T) (h₁ : Function.LeftInverse r₁ j₁)

/-- The original section difference on the two complementary modules. -/
def actualTwoOpenSplitRemainder : r₀.ker →ₗ[R] r₁.ker :=
  (actualSplitTailProjection j₁ r₁ h₁).comp (d.comp r₀.ker.subtype)

private def shear (l : r₀.ker →ₗ[R] T) : (T × r₀.ker) ≃ₗ[R] T × r₀.ker where
  toFun x := (x.1 + l x.2, x.2)
  invFun x := (x.1 - l x.2, x.2)
  left_inv x := Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv x := Prod.ext (sub_add_cancel _ _) rfl
  map_add' x y := Prod.ext (by
    change x.1 + y.1 + l (x.2 + y.2) = x.1 + l x.2 + (y.1 + l y.2)
    rw [map_add]
    abel) rfl
  map_smul' r x := Prod.ext (by
    change r • x.1 + l (r • x.2) = r • (x.1 + l x.2)
    rw [map_smul, smul_add]) rfl

include h₀ in
/-- The split difference identifies the same actual tail inclusions in both terms. -/
theorem actualTwoOpenDifference_splitRemainder_preservesTail
    (hd : d.comp j₀ = j₁) :
    ∃ e₀ : A ≃ₗ[R] T × r₀.ker, ∃ e₁ : B ≃ₗ[R] T × r₁.ker,
      (∀ x, e₁ (d x) =
        (LinearMap.id.prodMap (actualTwoOpenSplitRemainder d r₀ j₁ r₁ h₁)) (e₀ x)) ∧
      (∀ t, e₀ (j₀ t) = (t, 0)) ∧ (∀ t, e₁ (j₁ t) = (t, 0)) := by
  let l := r₁.comp (d.comp r₀.ker.subtype)
  let e₀ := (actualSplitTailEquiv j₀ r₀ h₀).trans (shear r₀ l)
  let e₁ := actualSplitTailEquiv j₁ r₁ h₁
  have hTail (x : T) : d (j₀ x) = j₁ x := LinearMap.congr_fun hd x
  have hRemoved := splitTailRemoved j₀ r₀ h₀
  refine ⟨e₀, e₁, (fun x => Prod.ext ?_ ?_), ?_, ?_⟩
  · change r₁ (d x) = r₀ x + r₁ (d ((actualSplitTailProjection j₀ r₀ h₀ x : r₀.ker) : A))
    conv_lhs => rw [← hRemoved x, map_add, hTail, map_add, h₁]
  · change actualSplitTailProjection j₁ r₁ h₁ (d x) =
      actualSplitTailProjection j₁ r₁ h₁ (d (actualSplitTailProjection j₀ r₀ h₀ x : A))
    conv_lhs => rw [← hRemoved x, map_add, hTail, map_add, actualSplitTailProjection_tail, zero_add]
  · intro t
    change (r₀ (j₀ t) + l (actualSplitTailProjection j₀ r₀ h₀ (j₀ t)),
      actualSplitTailProjection j₀ r₀ h₀ (j₀ t)) = _
    rw [actualSplitTailProjection_tail, h₀, map_zero, add_zero]
  · intro t
    change (r₁ (j₁ t), actualSplitTailProjection j₁ r₁ h₁ (j₁ t)) = _
    rw [h₁, actualSplitTailProjection_tail]

include h₀ in
/-- Every original two-open difference whose common tail is an isomorphism
is linearly the direct sum of the tail identity and the reduced difference.
The equivalences retain the exact original section map. -/
theorem actualTwoOpenDifference_splitRemainder
    (hd : d.comp j₀ = j₁) :
    ∃ e₀ : A ≃ₗ[R] T × r₀.ker, ∃ e₁ : B ≃ₗ[R] T × r₁.ker,
      ∀ x, e₁ (d x) =
        (LinearMap.id.prodMap (actualTwoOpenSplitRemainder d r₀ j₁ r₁ h₁)) (e₀ x) := by
  obtain ⟨a, b, h, _, _⟩ :=
    actualTwoOpenDifference_splitRemainder_preservesTail d j₀ r₀ h₀ j₁ r₁ h₁ hd
  exact ⟨a, b, h⟩

end WP.AlgebraicGeometry
