import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothCanonicalAffineDifferential
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineDivisorTangentRestriction
import Papers.WP.Proof.AlgebraicGeometry.AffineOpenModuleScalarComparison

/-! The actual canonical differential comparison on a smooth curve
commutes with restriction to the original smaller affine opens. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace KaehlerDifferential

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} [X.IsSeparated]
  {q : X ⟶ Spec (CommRingCat.of K)} [SmoothOfRelativeDimension 1 q]

private abbrev ground {W : X.Opens} (hW : IsAffineOpen W) :=
  actualAffineMapAlgebra (hW.fromSpec ≫ q)

variable {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)

omit [X.IsSeparated] [SmoothOfRelativeDimension 1 q] in
/-- The original restriction of affine functions commutes with the base field. -/
theorem actualSmoothAffineRestrictionScalarTower :
    let := ground (q := q) hU
    let := ground (q := q) hV
    let : Algebra Γ(X, U) Γ(X, V) := (openCoefficientRestriction h).toAlgebra
    IsScalarTower K Γ(X, U) Γ(X, V) := by
  let := ground (q := q) hU
  let := ground (q := q) hV
  let : Algebra Γ(X, U) Γ(X, V) := (openCoefficientRestriction h).toAlgebra
  let r := X.presheaf.map (homOfLE h).op
  have hr : Spec.map r ≫ hU.fromSpec = hV.fromSpec := hU.map_fromSpec hV (homOfLE h).op
  have hp : Spec.preimage (hV.fromSpec ≫ q) = Spec.preimage (hU.fromSpec ≫ q) ≫ r := by
    rw [← hr, Category.assoc, Spec.preimage_comp, Spec.preimage_map]
  exact IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom hp)

variable (F : ∀ x : X, ActualRelativeCanonicalModuleFrame q x) {x y : X}
  (hx : U ≤ (F x).originalOpen) (hy : V ≤ (F y).originalOpen)

set_option maxHeartbeats 2000000 in
-- Check the two maps on the genuine derivatives, which span the Kähler module.
/-- The original smooth canonical readout commutes with ordinary affine
restriction on every original differential, even when the two frames differ. -/
theorem actualSmoothCanonicalAffineSectionEquiv_restrict
    (m : Γ(actualCanonicalModuleAtlasLine F, U)) :
    let := ground (q := q) hU
    let := ground (q := q) hV
    let : Algebra Γ(X, U) Γ(X, V) := (openCoefficientRestriction h).toAlgebra
    let := actualSmoothAffineRestrictionScalarTower (q := q) hU hV h
    actualSmoothCanonicalAffineSectionEquiv F hV hy
        (openModuleRestriction (actualCanonicalModuleAtlasLine F) h m) =
      actualAffineTangentDifferentialMap (K := K)
        (actualSmoothCanonicalAffineSectionEquiv F hU hx m) := by
  let := ground (q := q) hU
  let := ground (q := q) hV
  let : Algebra Γ(X, U) Γ(X, V) := (openCoefficientRestriction h).toAlgebra
  let := actualSmoothAffineRestrictionScalarTower (q := q) hU hV h
  let E := actualSmoothCanonicalAffineSectionEquiv F hU hx
  let E' := actualSmoothCanonicalAffineSectionEquiv F hV hy
  let M := actualCanonicalModuleAtlasLine F
  let α := openModuleRestriction M h
  let β := actualAffineTangentDifferentialMap (K := K) (A := Γ(X, U)) (C := Γ(X, V))
  let P (ω : Ω[Γ(X, U)⁄K]) := E' (α (E.symm ω)) = β ω
  have hD (a : Γ(X, U)) : P (D K Γ(X, U) a) := by
    have h₀ : E.symm (D K Γ(X, U) a) =
        actualCanonicalModuleAtlasLine_affineDerivative F hU hx a := by
      apply E.injective
      rw [LinearEquiv.apply_symm_apply]
      exact (actualSmoothCanonicalAffineSectionEquiv_D F hU hx a).symm
    have h₁ : α (actualCanonicalModuleAtlasLine_affineDerivative F hU hx a) =
        actualCanonicalModuleAtlasLine_affineDerivative F hV hy (openCoefficientRestriction h a) :=
      (actualCanonicalModuleAtlasLine_affineDerivative_restrict F hU hV h hx a).trans
        (actualCanonicalModuleAtlasLine_affineDerivative_compare F hV (h.trans hx) hy _)
    change E' (α (E.symm (D K Γ(X, U) a))) = β (D K Γ(X, U) a)
    rw [h₀, h₁]
    exact (actualSmoothCanonicalAffineSectionEquiv_D F hV hy _).trans
      (actualAffineTangentDifferentialMap_D a).symm
  have hAll (ω : Ω[Γ(X, U)⁄K]) : P ω := by
    have hw : ω ∈ Submodule.span Γ(X, U) (Set.range (D K Γ(X, U))) := by
      rw [span_range_derivation]
      trivial
    refine Submodule.span_induction (fun _ ⟨a, ha⟩ => ha ▸ hD a) ?_ ?_ ?_ hw
    · dsimp only [P]
      simp only [map_zero]
    · intro a b _ _ ha hb
      dsimp only [P] at ha hb ⊢
      simp only [map_add, ha, hb]
    · intro a ω _ hω
      dsimp only [P] at hω ⊢
      rw [E.symm.map_smul, map_smulₛₗ, E'.map_smul, β.map_smul, ← hω]
      exact IsScalarTower.algebraMap_smul Γ(X, V) a _
  have hm := hAll (E m)
  change E' (α (E.symm (E m))) = β (E m) at hm
  rwa [LinearEquiv.symm_apply_apply] at hm

end WP.AlgebraicGeometry.MarkedCurves
