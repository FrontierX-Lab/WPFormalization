import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeCanonicalFramedAtlas

/-! The actual affine comparison is transported from the original spectrum
of the open ring to the original open scheme and its selected frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ActualRelativeCanonicalPointFrame

variable {R : Type} [CommRing R] {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of R)}
  {x y z : X} (F : ActualRelativeCanonicalPointFrame p x)
  (G : ActualRelativeCanonicalPointFrame p y) (H : ActualRelativeCanonicalPointFrame p z)
  {W : X.Opens} (hW : IsAffineOpen W)
  (h : W ≤ F.originalOpen) (k : W ≤ G.originalOpen) (l : W ≤ H.originalOpen)

private abbrev unit (Y : Scheme.{0}) := SheafOfModules.unit Y.ringCatSheaf

/-- The actual affine pullback of the original chart line is the inverse
image of its restriction to the exact original open. -/
def affineLineOnIso : (Scheme.Modules.pullback (F.affineToChart hW h)).obj F.chart.line ≅
    (Scheme.Modules.pullback hW.isoSpec.inv).obj (F.lineOn h) :=
  let j := X.homOfLE h ≫ F.chart.frameOpenToChart F.principal
  ((Scheme.Modules.pullbackComp hW.isoSpec.inv j).app F.chart.line).symm ≪≫
    (Scheme.Modules.pullback hW.isoSpec.inv).mapIso
      (((Scheme.Modules.restrictFunctorIsoPullback j).app F.chart.line).symm ≪≫
        F.chart.framedLineOnChartIso F.principal h)

/-- The inverse of the original affine representation recovers the same
actual module on the original open. -/
def affineSchemePullbackCancel :
    Scheme.Modules.pullback hW.isoSpec.inv ⋙ Scheme.Modules.pullback hW.isoSpec.hom ≅ 𝟭 _ :=
  Scheme.Modules.pullbackComp hW.isoSpec.hom hW.isoSpec.inv ≪≫
    Scheme.Modules.pullbackCongr hW.isoSpec.hom_inv_id ≪≫ Scheme.Modules.pullbackId W.toScheme

/-- On an actual affine subopen, the rank-one original coefficient module
has the frame obtained by pulling back the selected actual frame. -/
def affineLineOn_coefficientFrame :
    letI := (Spec.preimage (hW.fromSpec ≫ p)).hom.toAlgebra
    Γ(X, W) ≃ₗ[Γ(X, W)]
      (F.chart.groundedLineOn hW.fromSpec (F.affineToChart hW h)
        (F.affineToChart_comp hW h)).coefficientModule := by
  letI := (Spec.preimage (hW.fromSpec ≫ p)).hom.toAlgebra
  let a := F.chart.groundedLineOn_pullback hW.fromSpec (F.affineToChart hW h)
    (F.affineToChart_comp hW h)
  let Fpull := Scheme.Modules.pullback hW.isoSpec.inv
  let u := ((Scheme.Modules.restrictFunctorIsoPullback hW.isoSpec.inv).app
      (unit W.toScheme)).symm ≪≫ Scheme.Modules.restrictUnitIso hW.isoSpec.inv
  let frame := a.symm ≪≫ F.affineLineOnIso hW h ≪≫ Fpull.mapIso (F.lineOnIso h) ≪≫ u
  let moduleFrame := (tilde.fullyFaithfulFunctor (R := Γ(X, W))).preimageIso
    (tildeSelf ≪≫ frame.symm)
  exact moduleFrame.toLinearEquiv

/-- The original affine comparison between two actual frame lines, still
viewed over the same original affine spectrum. -/
def affineLineComparisonSpec : (Scheme.Modules.pullback hW.isoSpec.inv).obj (F.lineOn h) ≅
    (Scheme.Modules.pullback hW.isoSpec.inv).obj (G.lineOn k) :=
  (F.affineLineOnIso hW h).symm ≪≫
    F.chart.lineCompareOn hW.fromSpec (F.affineToChart hW h) (F.affineToChart_comp hW h)
      G.chart (G.affineToChart hW k) (G.affineToChart_comp hW k) ≪≫ G.affineLineOnIso hW k

/-- The original affine representation induces an equivalence on the
categories of actual modules. -/
instance affineSchemePullback_isEquivalence :
    (Scheme.Modules.pullback hW.isoSpec.inv).IsEquivalence :=
  Functor.IsEquivalence.mk' (Scheme.Modules.pullback hW.isoSpec.hom)
    (affineSchemePullbackCancel hW).symm
    (Scheme.Modules.pullbackComp hW.isoSpec.inv hW.isoSpec.hom ≪≫
      Scheme.Modules.pullbackCongr hW.isoSpec.inv_hom_id ≪≫
      Scheme.Modules.pullbackId (Spec Γ(X, W)))

/-- This comparison lives on the literal original open scheme, where the
original framed lines are restricted. -/
def affineLineComparison : F.lineOn h ≅ G.lineOn k :=
  (Scheme.Modules.pullback hW.isoSpec.inv).preimageIso (F.affineLineComparisonSpec G hW h k)

/-- Pullback to the actual affine representation recovers exactly the
original two-chart comparison. -/
@[simp] theorem affineLineComparison_mapIso :
    (Scheme.Modules.pullback hW.isoSpec.inv).mapIso (F.affineLineComparison G hW h k) =
      F.affineLineComparisonSpec G hW h k := by
  apply Iso.ext
  simp [affineLineComparison]

/-- The contact of all three original charts on the same actual affine
subopen gives exactly the three-chart composition of their line comparisons. -/
theorem affineLineComparisonSpec_trans :
    F.affineLineComparisonSpec G hW h k ≪≫ G.affineLineComparisonSpec H hW k l =
      F.affineLineComparisonSpec H hW h l := by
  have hc := F.chart.lineCompareOn_cocycle hW.fromSpec
    (F.affineToChart hW h) (F.affineToChart_comp hW h)
    G.chart (G.affineToChart hW k) (G.affineToChart_comp hW k)
    H.chart (H.affineToChart hW l) (H.affineToChart_comp hW l)
    (H.affineLineOn_coefficientFrame hW l)
  have hh := congrArg Iso.hom hc
  have hComp := congrArg (fun t => (F.affineLineOnIso hW h).inv ≫ t ≫
    (H.affineLineOnIso hW l).hom) hh
  apply Iso.ext
  simpa only [affineLineComparisonSpec, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.hom_inv_id_assoc] using hComp

/-- Transport back to the same original open preserves the three-chart
composition. -/
theorem affineLineComparison_trans :
    F.affineLineComparison G hW h k ≪≫ G.affineLineComparison H hW k l =
      F.affineLineComparison H hW h l := by
  apply Iso.ext
  apply (Scheme.Modules.pullback hW.isoSpec.inv).map_injective
  change ((Scheme.Modules.pullback hW.isoSpec.inv).mapIso
      (F.affineLineComparison G hW h k ≪≫ G.affineLineComparison H hW k l)).hom =
    ((Scheme.Modules.pullback hW.isoSpec.inv).mapIso (F.affineLineComparison H hW h l)).hom
  rw [Functor.mapIso_trans, affineLineComparison_mapIso, affineLineComparison_mapIso,
    affineLineComparison_mapIso, affineLineComparisonSpec_trans]

/-- Comparing a selected actual frame line with itself is the identity
on the same original affine open. -/
@[simp] theorem affineLineComparison_refl :
    F.affineLineComparison F hW h h = Iso.refl _ := by
  let u := F.affineLineComparison F hW h h
  have hc := F.affineLineComparison_trans F F hW h h h
  apply Iso.ext
  apply (cancel_epi u.hom).mp
  simpa only [Iso.trans_hom, Iso.refl_hom, Category.comp_id] using congrArg Iso.hom hc

end WP.AlgebraicGeometry.MarkedCurves.ActualRelativeCanonicalPointFrame
