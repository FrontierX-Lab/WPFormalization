import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasFrameTensorSections

/-! The actual canonical frame tensor readout respects equality of
its literal affine coefficient maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [Field R] {X : Scheme.{0}} [X.IsSeparated]
  {p : X ⟶ Spec (CommRingCat.of R)}
  (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x) (x : X)
  {T : Type} [CommRing T] [Algebra (F x).ring T]

/-- The original tensor frame transports along equality of its actual
affine coefficient maps. -/
theorem actualCanonicalModuleAtlasLine_affineFrameTensorIso_congr
    {a b : (F x).ring ⟶ CommRingCat.of T} (h : a = b)
    (ha : a.hom = algebraMap (F x).ring T) (hb : b.hom = algebraMap (F x).ring T) :
    let h₀ : Spec.map a ≫ (F x).toOriginal = Spec.map b ≫ (F x).toOriginal :=
      congrArg (fun r ↦ Spec.map r ≫ (F x).toOriginal) h
    (Scheme.Modules.pullbackCongr h₀).app (actualCanonicalModuleAtlasLine F) ≪≫
      actualCanonicalModuleAtlasLine_affineFrameTensorIso F x (T := T) b hb =
        actualCanonicalModuleAtlasLine_affineFrameTensorIso F x (T := T) a ha := by
  subst b
  change Iso.refl _ ≪≫ actualCanonicalModuleAtlasLine_affineFrameTensorIso F x (T := T) a ha = _
  rw [Iso.refl_trans]

/-- The actual pullback transport composes morphism equalities
through the literal original scheme functors. -/
theorem actualPullbackCongr_app_trans {U V : Scheme.{0}} {a b c : U ⟶ V}
    (h : a = b) (k : b = c) (M : V.Modules) :
    (Scheme.Modules.pullbackCongr h).app M ≪≫ (Scheme.Modules.pullbackCongr k).app M =
      (Scheme.Modules.pullbackCongr (h.trans k)).app M := by
  subst b
  subst c
  change Iso.refl _ ≪≫ Iso.refl _ = Iso.refl _
  rw [Iso.refl_trans]

end WP.AlgebraicGeometry.MarkedCurves
