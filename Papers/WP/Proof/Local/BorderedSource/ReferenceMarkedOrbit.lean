import Papers.WP.Proof.Local.BorderedSource.ReferenceCurveCoordinates

/-! The geometric marking induces the actual quotient homeomorphism before
and after reading a fixed positive interior geodesic in its reference marking. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped UpperHalfPlane

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.FN (PeripheralSystem)

variable {Γ Δ : SurfaceGroup} (e : Deck Γ ≃* Deck Δ) (f : ℍ ≃ₜ ℍ)
  (hf : ∀ a : Deck Γ, ∀ z : ℍ, f (a • z) = e a • f z)

private def liftMarkedOrbit : OrbitSurface Γ → OrbitSurface Δ :=
  Quotient.lift (projection Δ ∘ f) (by
    intro x y h
    have hEq : projection Γ x = projection Γ y := Quotient.sound h
    obtain ⟨a,ha⟩ := (projection_eq_iff Γ x y).mp hEq
    change projection Δ (f x) = projection Δ (f y)
    rw [←ha,hf]
    exact (projection_smul Δ (e a) (f x)).symm)

private theorem liftMarkedOrbit_continuous : Continuous (liftMarkedOrbit e f hf) := by
  apply (isOpenQuotientMap_projection Γ).isQuotientMap.continuous_iff.mpr
  exact (continuous_projection Δ).comp f.continuous

include hf in
private theorem inverseMarking (a : Deck Δ) (z : ℍ) :
    f.symm (a • z) = e.symm a • f.symm z := by
  apply f.injective
  rw [f.apply_symm_apply,hf,e.apply_symm_apply,f.apply_symm_apply]

/-- The actual orbit quotient of a deck-equivariant plane homeomorphism.
The projected marking and its inverse are continuous on the literal
quotients. -/
def markedOrbitHomeomorph : OrbitSurface Γ ≃ₜ OrbitSurface Δ where
  toFun := liftMarkedOrbit e f hf
  invFun := liftMarkedOrbit e.symm f.symm (inverseMarking e f hf)
  left_inv x := by
    obtain ⟨z,rfl⟩ := projection_surjective Γ x
    change projection Γ (f.symm (f z)) = projection Γ z
    rw [f.symm_apply_apply]
  right_inv x := by
    obtain ⟨z,rfl⟩ := projection_surjective Δ x
    change projection Δ (f (f.symm z)) = projection Δ z
    rw [f.apply_symm_apply]
  continuous_toFun := liftMarkedOrbit_continuous e f hf
  continuous_invFun := liftMarkedOrbit_continuous e.symm f.symm (inverseMarking e f hf)

/-- Passing to the full reference quotient tracks the SAME represented
group and commutes with the original quotient projection at every lift. -/
theorem actual_reference_marking_homeomorph {R : CofiniteSurfaceGroup} {n : ℕ}
    {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (ρ : BorderedWP.MarkedRepresentation P L) :
    ∃ (F : ℍ ≃ₜ ℍ) (E : OrbitSurface R.val ≃ₜ OrbitSurface (BorderedWP.markedImage ρ)),
      ∀ z : ℍ, E (projection R.val z) = projection (BorderedWP.markedImage ρ) (F z) := by
  obtain ⟨F,_,hF⟩ := ρ.property.marking
  let e := markedReferenceDeckEquiv ρ
  have hMark : ∀ a : Deck R.val, ∀ z : ℍ, F (a • z) = e a • F z := hF
  exact ⟨F,markedOrbitHomeomorph e F hMark,fun _ => rfl⟩

end WP.V5.Local.BorderedSource
