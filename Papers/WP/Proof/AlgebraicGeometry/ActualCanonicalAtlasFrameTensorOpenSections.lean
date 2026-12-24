import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasFrameTensorSections
import Papers.WP.Proof.AlgebraicGeometry.ActualAffinePushforwardAdjointSections

/-! The real tensor frame reads the actual local affine coefficients. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} [X.IsSeparated]
  {p : X ⟶ Spec (CommRingCat.of K)}
  (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x) (x : X)
  {T : Type} [CommRing T] [Algebra (F x).ring T]
  (a : (F x).ring ⟶ CommRingCat.of T) (ha : a.hom = algebraMap (F x).ring T)

private abbrev O := (F x).originalOpen
private abbrev M := actualCanonicalModuleAtlasLine F
private abbrev u := (F x).toOriginal
private abbrev v := Spec.map a ≫ u F x
private abbrev A := (F x).ring

set_option maxRecDepth 2500 in
set_option maxHeartbeats 2500000 in
-- Interpret the original frame generator first and use the actual coefficient map on the subopen.
/-- On a genuine original subopen containing the image of the affine
source, the actual tensor adjunct sends a section to its coordinate
pulled back into the literal original tensor frame. -/
theorem actualCanonicalModuleAtlasLine_affineFrameTensorIso_adjoint_subopen
    {V : X.Opens} (hV : V ≤ O F x) (e : (v F x a) ⁻¹ᵁ V = ⊤) (t : Γ(M F, V)) :
    let := (F x).ground
    let L := (F x).line.coefficientModule
    let P := ModuleCat.of T (T ⊗[A F x] L)
    let N := tilde (R := CommRingCat.of T) P
    let d := (Scheme.Modules.pullbackPushforwardAdjunction (v F x a)).homEquiv (M F) N
      (actualCanonicalModuleAtlasLine_affineFrameTensorIso F x a ha).hom
    let c := actualCanonicalModuleAtlasLine_sectionFrame F hV t
    affinePushforwardAdjointTop (v F x a) d e t =
      (tilde.isoTop (R := CommRingCat.of T) P).hom
        (affineTargetSectionMap (v F x a) e c ⊗ₜ[A F x] (F x).frame 1) := by
  let := (F x).ground
  let L := (F x).line.coefficientModule
  let P := ModuleCat.of T (T ⊗[A F x] L)
  let N := tilde (R := CommRingCat.of T) P
  let w := v F x a
  let d := (Scheme.Modules.pullbackPushforwardAdjunction w).homEquiv (M F) N
    (actualCanonicalModuleAtlasLine_affineFrameTensorIso F x a ha).hom
  let e₀ := (u F x).preimage_opensRange
  let eO : w ⁻¹ᵁ O F x = ⊤ := congrArg (fun W ↦ (Spec.map a) ⁻¹ᵁ W) e₀
  let c := actualCanonicalModuleAtlasLine_sectionFrame F hV t
  let b := (actualCanonicalModuleAtlasLine_sectionFrame F (show O F x ≤ O F x from le_rfl)).symm 1
  let bV := (M F).presheaf.map (homOfLE hV).op b
  have hb : actualCanonicalModuleAtlasLine_sectionFrame F (show O F x ≤ O F x from le_rfl) b = 1 :=
    LinearEquiv.apply_symm_apply _ _
  have hbV : actualCanonicalModuleAtlasLine_sectionFrame F hV bV = 1 := by
    have hr := actualCanonicalModuleAtlasLine_sectionFrame_restrict F
      (show O F x ≤ O F x from le_rfl) hV b
    change actualCanonicalModuleAtlasLine_sectionFrame F hV bV =
      X.presheaf.map (homOfLE hV).op (actualCanonicalModuleAtlasLine_sectionFrame F
        (show O F x ≤ O F x from le_rfl) b) at hr
    rw [hb, map_one] at hr
    exact hr
  have ht : t = c • bV := by
    apply (actualCanonicalModuleAtlasLine_sectionFrame F hV).injective
    rw [map_smul, hbV, smul_eq_mul, mul_one]
  have hTop : affinePushforwardAdjointTop w d eO b =
      (tilde.isoTop (R := CommRingCat.of T) P).hom ((1 : T) ⊗ₜ[A F x] (F x).frame 1) := by
    have h₀ := actualCanonicalModuleAtlasLine_affineFrameTensorIso_adjoint_fullChart F x a ha b
    change affinePushforwardAdjointTop w d eO b =
      (tilde.isoTop (R := CommRingCat.of T) P).hom
        ((1 : T) ⊗ₜ[A F x] (F x).frame (affineTargetSectionMap (u F x) e₀
          (actualCanonicalModuleAtlasLine_sectionFrame F (show O F x ≤ O F x from le_rfl) b))) at h₀
    rw [hb, map_one] at h₀
    exact h₀
  change affinePushforwardAdjointTop w d e t =
    (tilde.isoTop (R := CommRingCat.of T) P).hom
      (affineTargetSectionMap w e c ⊗ₜ[A F x] (F x).frame 1)
  have hRest : affinePushforwardAdjointTop w d e bV = affinePushforwardAdjointTop w d eO b :=
    affinePushforwardAdjointTop_restrict w d hV eO e b
  rw [ht, affinePushforwardAdjointTop_smul, hRest, hTop]
  rw [← (tilde.isoTop (R := CommRingCat.of T) P).hom.hom.map_smul,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end WP.AlgebraicGeometry.MarkedCurves
