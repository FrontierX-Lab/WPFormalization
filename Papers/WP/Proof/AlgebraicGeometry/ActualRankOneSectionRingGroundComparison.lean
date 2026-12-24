import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionRingGroundPullback

/-! Equality of actual pullback diagrams yields equality of the original
section-ring maps in the chosen source and target frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

section Equality

variable {R K : Type} [CommRing R] [CommRing K] {X Y : Scheme.{0}}
  {M : X.Modules} {N : Y.Modules} {ι κ : Type}
  (U : ι → X.Opens) (F : ∀ i, M.over (U i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (U i)))
  (V : κ → Y.Opens) (G : ∀ i, N.over (V i) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (V i)))
  (q : X ⟶ Spec (CommRingCat.of R)) (p : Y ⟶ Spec (CommRingCat.of K))
  (hU : iSup U = ⊤) (hV : iSup V = ⊤)

set_option maxHeartbeats 400000 in
-- Transport preserves the actual pulled module and both independently chosen frames.
/-- The exact original section-ring comparison is independent of the
description of its actual morphism and transported line identification. -/
theorem actualRankOneSectionRing_groundPullbackToFrames_congr
    (f g : Y ⟶ X) (h : f = g)
    (b : (Scheme.Modules.pullback f).obj M ≅ N)
    (c : (Scheme.Modules.pullback g).obj M ≅ N)
    (hc : (Scheme.Modules.pullbackCongr h).app M ≪≫ c = b) :
    actualRankOneSectionRing_groundPullbackToFrames U F V G q p f b hU hV =
      actualRankOneSectionRing_groundPullbackToFrames U F V G q p g c hU hV := by
  subst g
  have hb : c = b := by
    change Iso.refl _ ≪≫ c = b at hc
    simpa only [Iso.refl_trans] using hc
  subst b
  rfl

end Equality

end WP.AlgebraicGeometry.MarkedCurves
