import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasOpenRestriction

/-! Actual affine canonical frames restrict to genuine affine charts
of any open subscheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {X Y : Scheme.{0}}
  {p : X ⟶ Spec (CommRingCat.of R)} {q : Y ⟶ Spec (CommRingCat.of R)}
  (f : Y ⟶ X) [IsOpenImmersion f] (hf : f ≫ p = q)

set_option maxHeartbeats 1200000 in
-- Restrict the coefficient module through the original affine chart inside the open subscheme.
include hf in
/-- An actual original canonical frame at the image point supplies
an actual canonical frame at the point of the open subscheme. -/
theorem exists_actualCanonicalModuleFrame_onOpen {y : Y}
    (F : ActualRelativeCanonicalModuleFrame p (f y)) :
    Nonempty (ActualRelativeCanonicalModuleFrame q y) := by
  have hy : y ∈ f ⁻¹ᵁ F.originalOpen := F.originalOpen_mem
  obtain ⟨T, g, hgOpen, hgMem, hgRange⟩ := Scheme.exists_affine_mem_range_and_range_subset hy
  let _ : IsOpenImmersion g := hgOpen
  have hRange : Set.range (g ≫ f) ⊆ Set.range F.toOriginal := by
    rintro _ ⟨x, rfl⟩
    exact hgRange ⟨x, rfl⟩
  let k := IsOpenImmersion.lift F.toOriginal (g ≫ f) hRange
  have hk : k ≫ F.toOriginal = g ≫ f := IsOpenImmersion.lift_fac _ _ _
  let _ : IsOpenImmersion (k ≫ F.toOriginal) := hk ▸ inferInstanceAs (IsOpenImmersion (g ≫ f))
  let _ : IsOpenImmersion k := IsOpenImmersion.of_comp k F.toOriginal
  let _ := F.ground
  let _ : Algebra F.ring T := actualAffineMapAlgebra k
  let _ : Algebra R T := actualAffineMapAlgebra (g ≫ q)
  let _ : Algebra.Etale F.ring T := actualAffineMapAlgebra_etale k
  let _ : IsScalarTower R F.ring T := by
    have h : k ≫ (F.toOriginal ≫ p) = g ≫ q := by
      rw [← Category.assoc, hk, Category.assoc, hf]
    have h0 := actualAffineMapAlgebra_compTower (F.toOriginal ≫ p) k
    rw [h] at h0
    have ha : actualAffineMapAlgebra (F.toOriginal ≫ p) = F.ground := by
      rw [F.projection_eq]
      apply Algebra.algebra_ext
      intro a
      change (Spec.preimage (Spec.map (CommRingCat.ofHom (algebraMap R F.ring)))) a =
        algebraMap R F.ring a
      rw [Spec.preimage_map]
      rfl
    rw [ha] at h0
    exact h0
  refine ⟨{
    ring := T
    ground := inferInstance
    toOriginal := g
    openImmersion := hgOpen
    point := hgMem
    projection_eq := ?_
    line := F.line.affineRestriction (T := T)
    frame := F.line.affineRestrictionFrame F.frame }⟩
  change g ≫ q = Spec.map (Spec.preimage (g ≫ q))
  exact (Spec.map_preimage (g ≫ q)).symm

end WP.AlgebraicGeometry.MarkedCurves
