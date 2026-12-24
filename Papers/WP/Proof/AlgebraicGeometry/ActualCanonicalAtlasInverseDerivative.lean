import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasSectionDerivative
import Mathlib.RingTheory.Derivation.Basic

/-! The actual original affine canonical derivative of an inverse
coefficient satisfies the usual inverse-coordinate identity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace KaehlerDifferential
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} {f : X ⟶ projectiveLine K} [X.IsSeparated]
  (F : ∀ x : X, ActualRelativeCanonicalModuleFrame (f ≫ lineStructureMorphism K) x)

/-- On the actual affine open, canonical derivatives of inverse
coefficients differ by exactly the square of the inverse and the sign. -/
theorem actualCanonicalAtlasSectionDerivative_of_mul_eq_one
    {U : X.Opens} (hU : IsAffineOpen U) {a b : Γ(X, U)} (h : a * b = 1) :
    actualCanonicalAtlasSectionDerivative F hU a =
      -a ^ 2 • actualCanonicalAtlasSectionDerivative F hU b := by
  let M := actualCanonicalModuleAtlasLine F
  let W (i : X) := U ⊓ (F i).originalOpen
  let S : TopCat.Sheaf AddCommGrpCat X.carrier := (SheafOfModules.toSheaf X.ringCatSheaf).obj M
  have hCover : U ≤ iSup W := by
    intro x hx
    exact Opens.mem_iSup.mpr ⟨x, hx, (F x).originalOpen_mem⟩
  apply S.eq_of_locally_eq' W U (fun _ => homOfLE inf_le_left) hCover
  intro i
  let hW := hU.inf (F i).originalOpen_isAffine
  let j : W i ≤ U := inf_le_left
  let k : W i ≤ (F i).originalOpen := inf_le_right
  let ρ := X.presheaf.map (homOfLE j).op
  let := actualAffineMapAlgebra (hW.fromSpec ≫ f ≫ lineStructureMorphism K)
  have hp : ρ a * ρ b = 1 := by
    rw [← map_mul, h, map_one]
  change openModuleRestriction M j (actualCanonicalAtlasSectionDerivative F hU a) =
    openModuleRestriction M j (-a ^ 2 • actualCanonicalAtlasSectionDerivative F hU b)
  rw [map_smulₛₗ, actualCanonicalAtlasSectionDerivative_restrict F hU hW j k,
    actualCanonicalAtlasSectionDerivative_restrict F hU hW j k]
  change actualCanonicalModuleAtlasLine_sectionsFundamental F hW k
    (D K Γ(X, W i) (ρ a)) = ρ (-a ^ 2) •
      actualCanonicalModuleAtlasLine_sectionsFundamental F hW k (D K Γ(X, W i) (ρ b))
  rw [map_neg, map_pow, (D K Γ(X, W i)).leibniz_of_mul_eq_one hp, map_smul]

end WP.AlgebraicGeometry.MarkedCurves
