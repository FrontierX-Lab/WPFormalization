import Papers.WP.Proof.AlgebraicGeometry.ActualStableCanonicalLogarithmicLine
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkingIdealFamilyIsoComposition
import Papers.WP.Proof.Geometry.ActualModuleHomPullbackTransport

/-! The actual logarithmic line comparison composes for exact original
isomorphisms of stable families and their ordered marks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocallyNoetherian (Spec (CommRingCat.of R))]
  {g n : ℕ} {F H J : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
  (a : MarkedFamilyIso H.prestable.projection F.prestable.projection
    H.prestable.marks F.prestable.marks)
  (b : MarkedFamilyIso J.prestable.projection H.prestable.projection
    J.prestable.marks H.prestable.marks)

set_option maxHeartbeats 630000 in
-- Normalize both arguments to the same composed inverse-image functor.
/-- The actual original logarithmic line isomorphisms compose, including
the whole ordered marking ideal and the actual canonical coefficient module. -/
theorem actualStableCanonicalLogarithmicLine_familyIso_comp :
    (Scheme.Modules.pullback b.iso.hom).mapIso (actualStableCanonicalLogarithmicLine_familyIso a) ≪≫
      actualStableCanonicalLogarithmicLine_familyIso b =
    (Scheme.Modules.pullbackComp b.iso.hom a.iso.hom).app
        (actualStableCanonicalLogarithmicLine F) ≪≫
      actualStableCanonicalLogarithmicLine_familyIso (b.trans a) := by
  let p := a.iso.hom
  let t := b.iso.hom
  let I := actualStableMarkingIdealModule F
  let M := actualStableCanonicalModuleLine F
  let α := Scheme.Modules.pullbackComp t p
  let e₁ := actualStableMarkingIdealModule_familyIso a
  let e₂ := actualStableMarkingIdealModule_familyIso b
  let e₀ := actualStableMarkingIdealModule_familyIso (b.trans a)
  let m₁ := actualStableCanonicalModuleLine_familyIso a
  let m₂ := actualStableCanonicalModuleLine_familyIso b
  let m₀ := actualStableCanonicalModuleLine_familyIso (b.trans a)
  have hI : (α.app I).symm ≪≫ (Scheme.Modules.pullback t).mapIso e₁ ≪≫ e₂ = e₀ := by
    change (α.app I).symm ≪≫
      ((Scheme.Modules.pullback t).mapIso (actualStableMarkingIdealModule_familyIso a) ≪≫
        actualStableMarkingIdealModule_familyIso b) = _
    rw [actualStableMarkingIdealModule_familyIso_comp]
    exact Iso.symm_self_id_assoc _ _
  have hM : (α.app M).symm ≪≫ (Scheme.Modules.pullback t).mapIso m₁ ≪≫ m₂ = m₀ := by
    change (α.app M).symm ≪≫
      ((Scheme.Modules.pullback t).mapIso (actualStableCanonicalModuleLine_familyIso a) ≪≫
        actualStableCanonicalModuleLine_familyIso b) = _
    rw [actualStableCanonicalModuleLine_familyIso_comp]
    exact Iso.symm_self_id_assoc _ _
  apply Iso.ext
  change (Scheme.Modules.pullback t).map (transport p e₁ m₁) ≫ transport t e₂ m₂ =
    α.hom.app (homSheaf F.prestable.curve I M) ≫ transport (t ≫ p) e₀ m₀
  rw [← hI, ← hM, transport_comp]
  exact (Iso.hom_inv_id_assoc (α.app (homSheaf F.prestable.curve I M)) _).symm

end WP.AlgebraicGeometry.MarkedCurves
