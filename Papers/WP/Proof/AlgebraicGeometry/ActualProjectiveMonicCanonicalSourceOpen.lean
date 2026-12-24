import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveMonicAffineScheme
import Papers.WP.Proof.AlgebraicGeometry.ActualMonogenicAffineCanonicalEtaleRefinement
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeCanonicalModuleTransition

/-! The actual original canonical atlas compares with the genuine
finite dual on every original affine overlap with the monic atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Polynomial TensorProduct TopologicalSpace
open scoped TensorProduct
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents

namespace WP.AlgebraicGeometry.MarkedCurves.ActualProjectiveLineMonicPresentation

variable {K : Type} [Field K] {X : Scheme.{0}} {E : X ⟶ projectiveLine K}
  [IsFinite E] (C : ActualProjectiveLineMonicPresentation E)

private abbrev P₀ := AdjoinRoot C.absolutePolynomial
private abbrev S₀ := Localization.Away C.polynomialCoefficient
private abbrev q := E ≫ lineStructureMorphism K
private abbrev H := C.absoluteSourceToOriginal.opensRange

variable {W : X.Opens} (hW : IsAffineOpen W) (h : W ≤ H C)

/-- The actual affine subopen maps into the monic spectrum through
its original open immersion. -/
def fromActualAffineSourceOpen : Spec Γ(X, W) ⟶ Spec (CommRingCat.of (P₀ C)) :=
  hW.isoSpec.inv ≫ X.homOfLE h ≫ C.absoluteSourceToOriginal.isoOpensRange.inv

instance fromActualAffineSourceOpen_isOpenImmersion :
    IsOpenImmersion (C.fromActualAffineSourceOpen hW h) := by
  unfold fromActualAffineSourceOpen
  infer_instance

@[reassoc, simp]
theorem fromActualAffineSourceOpen_comp :
    C.fromActualAffineSourceOpen hW h ≫ C.absoluteSourceToOriginal = hW.fromSpec := by
  simp only [fromActualAffineSourceOpen, Category.assoc, Scheme.Hom.isoOpensRange_inv_comp,
    Scheme.homOfLE_ι]
  exact hW.isoSpec_inv_ι

private abbrev monicGround := actualAffineMapAlgebra (hW.fromSpec ≫ q (E := E))

/-- The genuine coefficient-ring homomorphism from the monic chart to
the actual original affine source subopen. -/
@[instance_reducible]
def actualAffineSourceAlgebra : Algebra (P₀ C) Γ(X, W) :=
  actualAffineMapAlgebra (C.fromActualAffineSourceOpen hW h)

/-- The actual affine restriction of the monic source is étale over
the original monic coefficient ring. -/
theorem actualAffineSourceAlgebra_etale :
    letI := C.actualAffineSourceAlgebra hW h
    Algebra.Etale (P₀ C) Γ(X, W) :=
  actualAffineMapAlgebra_etale (C.fromActualAffineSourceOpen hW h)

/-- The monic source restriction acts over the same original field
as the actual framed canonical atlas. -/
theorem actualAffineSourceAlgebra_tower :
    letI := monicGround (E := E) hW
    letI := C.actualAffineSourceAlgebra hW h
    IsScalarTower K (P₀ C) Γ(X, W) := by
  let := monicGround (E := E) hW
  let := C.actualAffineSourceAlgebra hW h
  apply IsScalarTower.of_algebraMap_eq'
  have hc := Spec.preimage_comp (C.fromActualAffineSourceOpen hW h)
    (C.absoluteSourceToOriginal ≫ q (E := E))
  rw [← Category.assoc, C.fromActualAffineSourceOpen_comp hW h,
    C.absoluteSourceToOriginal_ground, Spec.preimage_map] at hc
  exact congrArg CommRingCat.Hom.hom hc

variable [CharZero K] [AlgebraicGeometry.IsReduced X]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1450000 in
-- Use the actual canonical frame restricted on the literal original subopen.
/-- On an actual affine overlap of the original canonical and monic
atlases, the genuine canonical module is the original finite dual
and the comparison preserves the actual fundamental differential. -/
theorem exists_actualAffineCanonicalFrameMonicSourceComparison
    (y : projectiveLine K) (hy : y ∈ C.openSet)
    {x : X} (F : ActualRelativeCanonicalModuleFrame (q (E := E)) x) (i : W ≤ F.originalOpen) :
    letI := monicGround (E := E) hW
    letI := C.actualAffineSourceAlgebra hW h
    letI := C.actualAffineSourceAlgebra_tower hW h
    letI := C.actualAffineSourceAlgebra_etale hW h
    letI := actualFiniteAlgebraDualModule (R := S₀ C) (B := P₀ C)
    ∃ e : (F.overlapCanonicalLine hW i).coefficientModule
        ≃ₗ[Γ(X, W)] Γ(X, W) ⊗[P₀ C] Module.Dual (S₀ C) (P₀ C),
      e.toLinearMap.comp (F.overlapCanonicalLine hW i).fundamental =
        actualMonogenicEtaleFundamentalDifferential
          (C.absoluteCoefficient_ne_zero y hy) C.absolutePolynomial_monic Γ(X, W) := by
  let := monicGround (E := E) hW
  let := C.actualAffineSourceAlgebra hW h
  let := C.actualAffineSourceAlgebra_tower hW h
  let := C.actualAffineSourceAlgebra_etale hW h
  let := actualFiniteAlgebraDualModule (R := S₀ C) (B := P₀ C)
  exact exists_actualMonogenicAffineCanonicalLineComparison
    (C.absoluteCoefficient_ne_zero y hy) C.absolutePolynomial_monic
    (F.overlapCanonicalLine hW i) (F.overlapCanonicalFrame hW i)
    (C.absoluteEquation_derivative_isRegular y hy)

omit [CharZero K] [AlgebraicGeometry.IsReduced X] in
/-- The original affine canonical and monic projection neighbourhoods
have an actual affine common subopen at every common source point. -/
theorem exists_actualAffineCanonicalMonicSourceOverlap [X.IsSeparated]
    {x : X} (F : ActualRelativeCanonicalModuleFrame (q (E := E)) x)
    (hx : x ∈ E ⁻¹ᵁ C.openSet) :
    ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ W ≤ F.originalOpen ∧ W ≤ H C := by
  let U := F.originalOpen
  let V := H C
  have hU : IsAffineOpen U := F.originalOpen_isAffine
  have hV : IsAffineOpen V := isAffineOpen_opensRange C.absoluteSourceToOriginal
  have hxV : x ∈ V := by
    change x ∈ C.absoluteSourceToOriginal.opensRange
    rw [C.absoluteSourceToOriginal_opensRange]
    exact hx
  exact ⟨U ⊓ V, hU.inf hV, ⟨F.originalOpen_mem, hxV⟩, inf_le_left, inf_le_right⟩

omit [CharZero K] [AlgebraicGeometry.IsReduced X] in
/-- Refining the actual monic target cover by the original canonical
frames still covers the whole original source. -/
theorem actualMonicCanonicalSource_intersectionCover
    (F : ∀ x : X, ActualRelativeCanonicalModuleFrame (q (E := E)) x)
    (hCover : (⨆ D : ActualProjectiveLineMonicPresentation E, D.openSet) = ⊤) :
    (⨆ x : X, ⨆ D : ActualProjectiveLineMonicPresentation E,
      (F x).originalOpen ⊓ D.absoluteSourceToOriginal.opensRange) = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  have hx : E x ∈ ⨆ D : ActualProjectiveLineMonicPresentation E, D.openSet := by
    rw [hCover]
    exact Set.mem_univ _
  obtain ⟨D, hD⟩ := Opens.mem_iSup.mp hx
  have hZ : x ∈ D.absoluteSourceToOriginal.opensRange := by
    rw [D.absoluteSourceToOriginal_opensRange]
    exact hD
  exact Opens.mem_iSup.mpr ⟨x, Opens.mem_iSup.mpr ⟨D, ⟨(F x).originalOpen_mem, hZ⟩⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.ActualProjectiveLineMonicPresentation
