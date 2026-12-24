import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasOpenDifferential

/-! On the original smooth affine opens of a curve, the actual canonical
line is its original Kähler differential module. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace KaehlerDifferential
open WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} [X.IsSeparated]
  {q : X ⟶ Spec (CommRingCat.of K)} [SmoothOfRelativeDimension 1 q]

private abbrev ground {U : X.Opens} (hU : IsAffineOpen U) :=
  actualAffineMapAlgebra (hU.fromSpec ≫ q)

omit [X.IsSeparated] in
private theorem affineSmooth {U : X.Opens} (hU : IsAffineOpen U) :
    let := ground hU (q := q)
    SmoothOfRelativeDimension 1 (Spec.algebraMap K Γ(X, U)) := by
  let := ground hU (q := q)
  have h : Spec.algebraMap K Γ(X, U) = hU.fromSpec ≫ q := Spec.map_preimage _
  have hq : SmoothOfRelativeDimension (0 + 1) (hU.fromSpec ≫ q) := inferInstance
  change SmoothOfRelativeDimension 1 (Spec.algebraMap K Γ(X, U))
  rw [h]
  exact hq

variable (F : ∀ x : X, ActualRelativeCanonicalModuleFrame q x)
  {U : X.Opens} {x : X} (hU : IsAffineOpen U) (h : U ≤ (F x).originalOpen)

private abbrev smoothLine :
    let := ground hU (q := q)
    ActualRelativeAffineCanonicalLine K Γ(X, U) :=
  let := ground hU (q := q)
  .smooth (affineSmooth (q := q) hU)

set_option maxHeartbeats 1400000 in
-- Compare both actual local presentations through their shared fundamental map.
/-- The genuine canonical sheaf sections on an original smooth affine
subopen are exactly the original Kähler differential module. -/
def actualSmoothCanonicalAffineSectionEquiv :
    let := ground hU (q := q)
    Γ(actualCanonicalModuleAtlasLine F, U) ≃ₗ[Γ(X, U)] Ω[Γ(X, U)⁄K] :=
  let := ground hU (q := q)
  let L := (F x).overlapCanonicalLine hU h
  (actualCanonicalModuleAtlasLine_affineSectionEquiv F hU h) ≪≫ₗ
    (L.compare (smoothLine (q := q) hU)).val

set_option maxHeartbeats 1400000 in
-- Apply the actual comparison to the original fundamental differential.
/-- The smooth affine comparison sends the genuine derivative section to
the derivative of the same original affine coefficient. -/
theorem actualSmoothCanonicalAffineSectionEquiv_D (a : Γ(X, U)) :
    let := ground hU (q := q)
    actualSmoothCanonicalAffineSectionEquiv F hU h
      (actualCanonicalModuleAtlasLine_affineDerivative F hU h a) = D K Γ(X, U) a := by
  let := ground hU (q := q)
  let L := (F x).overlapCanonicalLine hU h
  let W := smoothLine (q := q) hU
  let E := actualCanonicalModuleAtlasLine_affineSectionEquiv F hU h
  let ω := D K Γ(X, U) a
  change (L.compare W).val (E (E.symm (L.fundamental ω))) = ω
  rw [LinearEquiv.apply_symm_apply]
  exact DFunLike.congr_fun (L.compare W).property ω

end WP.AlgebraicGeometry.MarkedCurves
