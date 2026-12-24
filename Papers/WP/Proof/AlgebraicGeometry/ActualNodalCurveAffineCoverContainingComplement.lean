import Papers.WP.Proof.AlgebraicGeometry.ActualNodalCurveFiniteProjectiveLineMap

/-! The original finite pencil supplies one affine open containing the
complement of any open containing all original component generic points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents

namespace WP.AlgebraicGeometry.MarkedCurves

/-- A genuine affine open contains the whole complement of an original
open containing the generic point of every component of a nodal field curve. -/
theorem exists_actualNodalCurve_affineOpen_covering_complement
    {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} [IsReduced X]
    (q : X ⟶ Spec (CommRingCat.of K)) {g : ℕ} (P : PrestableFieldFibre q g) (G : X.Opens)
    (hGeneric : ∀ Z (hZ : Z ∈ irreducibleComponents X), hZ.1.genericPoint ∈ G) :
    ∃ W : X.Opens, IsAffineOpen W ∧ W ⊔ G = ⊤ := by
  obtain ⟨f, _, hFinite, hCover, _⟩ :=
    exists_actualNodalCurve_finiteProjectiveLineMap_polesInGenericOpen q P G hGeneric
  let _ : IsFinite f := hFinite
  exact ⟨f ⁻¹ᵁ (linePolynomialChart K true).opensRange,
    (isAffineOpen_opensRange (linePolynomialChart K true)).preimage f, hCover⟩

/-- If the given original open is affine, the resulting genuine two-open affine
cover keeps that open in the second position. -/
theorem exists_actualNodalCurve_twoAffineCover_with_given_open
    {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} [IsReduced X]
    (q : X ⟶ Spec (CommRingCat.of K)) {g : ℕ} (P : PrestableFieldFibre q g) (G : X.Opens)
    (hG : IsAffineOpen G)
    (hGeneric : ∀ Z (hZ : Z ∈ irreducibleComponents X), hZ.1.genericPoint ∈ G) :
    ∃ U : Bool → X.Opens, (∀ b, IsAffineOpen (U b)) ∧ iSup U = ⊤ ∧ U true = G := by
  obtain ⟨W, hW, hCover⟩ := exists_actualNodalCurve_affineOpen_covering_complement q P G hGeneric
  let U : Bool → X.Opens
    | false => W
    | true => G
  have hAff (b : Bool) : IsAffineOpen (U b) := by
    cases b
    · exact hW
    · exact hG
  refine ⟨U, hAff, ?_, rfl⟩
  apply top_unique
  intro x hx
  have h : x ∈ W ⊔ G := hCover.symm ▸ hx
  exact Opens.mem_iSup.mpr (h.elim (fun hx => ⟨false, hx⟩) (fun hx => ⟨true, hx⟩))

end WP.AlgebraicGeometry.MarkedCurves
