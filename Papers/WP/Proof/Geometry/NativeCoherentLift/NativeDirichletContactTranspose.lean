import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeDirichletSideContacts

/-! Original projective contact pairing and the swap of supporting sides
for the finite native Dirichlet quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Representation

/-- A true supporting contact of an original projective comparison. -/
def nativeDirichletContact {Γ : Subgroup PSL2} (a : Γ) : Set ℍ :=
  {x ∈ nativeClosedDirichlet Γ | dist x UpperHalfPlane.I = dist x (a • UpperHalfPlane.I)}

private theorem native_translate_distance {Γ : Subgroup PSL2} (a b : Γ) (x y : ℍ) :
    dist (a⁻¹ • x) (b • y) = dist x ((a * b) • y) := by
  have h := (isometry_smul ℍ (a : PSL2)).dist_eq (a⁻¹ • x) (b • y)
  change dist (a • (a⁻¹ • x)) (a • (b • y)) = _ at h
  rw [smul_inv_smul, ← mul_smul] at h
  exact h.symm

/-- The same projective side matrix sends the whole contact to the
opposite comparison contact, with the inverse action at every point. -/
theorem nativeContact_inv_mapsTo {Γ : Subgroup PSL2} (a : Γ) :
    MapsTo (fun x : ℍ => a⁻¹ • x) (nativeDirichletContact a)
      (nativeDirichletContact a⁻¹) := by
  intro x hx
  let z := UpperHalfPlane.I
  have hxC : ∀ b : Γ, dist x z ≤ dist x (b • z) := hx.1
  have hContact : dist x z = dist x (a • z) := hx.2
  have hFirst : dist (a⁻¹ • x) z = dist x (a • z) := by
    simpa only [one_smul, mul_one] using native_translate_distance a 1 x z
  have hSecond : dist (a⁻¹ • x) (a⁻¹ • z) = dist x z := by
    simpa only [mul_inv_cancel, one_smul] using native_translate_distance a a⁻¹ x z
  refine ⟨fun b => ?_, hFirst.trans (hContact.symm.trans hSecond.symm)⟩
  rw [hFirst, ← hContact, native_translate_distance]
  exact hxC (a * b)

def nativeDirichletContactEquiv {Γ : Subgroup PSL2} (a : Γ) :
    nativeDirichletContact a ≃ᵢ nativeDirichletContact a⁻¹ where
  toEquiv := {
    toFun := fun x => ⟨a⁻¹ • x.val, nativeContact_inv_mapsTo a x.property⟩
    invFun := fun x => ⟨a • x.val, by
      simpa only [inv_inv] using nativeContact_inv_mapsTo a⁻¹ x.property⟩
    left_inv := fun x => Subtype.ext (smul_inv_smul a x.val)
    right_inv := fun x => Subtype.ext (inv_smul_smul a x.val) }
  isometry_toFun := fun x y => (isometry_smul ℍ ((a⁻¹ : Γ) : PSL2)).edist_eq x.val y.val

/-- Transport of the original supporting inequalities reverses the
interior side of the paired contact. -/
theorem nativeDirichlet_pair_swaps_side {Γ : Subgroup PSL2} (a : Γ) (x : ℍ) :
    dist x UpperHalfPlane.I ≤ dist x (a • UpperHalfPlane.I) ↔
      dist (a⁻¹ • x) (a⁻¹ • UpperHalfPlane.I) ≤ dist (a⁻¹ • x) UpperHalfPlane.I := by
  let z := UpperHalfPlane.I
  have hFirst : dist (a⁻¹ • x) z = dist x (a • z) := by
    simpa only [one_smul, mul_one] using native_translate_distance a 1 x z
  have hSecond : dist (a⁻¹ • x) (a⁻¹ • z) = dist x z := by
    simpa only [mul_inv_cancel, one_smul] using native_translate_distance a a⁻¹ x z
  change dist x z ≤ dist x (a • z) ↔ dist (a⁻¹ • x) (a⁻¹ • z) ≤ dist (a⁻¹ • x) z
  rw [hFirst, hSecond]

#print axioms nativeDirichletContactEquiv
#print axioms nativeDirichlet_pair_swaps_side

end WP.V5.Stage1.CoherentLift
