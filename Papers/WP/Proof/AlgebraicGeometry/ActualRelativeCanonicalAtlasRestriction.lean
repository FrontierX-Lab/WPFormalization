import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeCanonicalAtlasGluing

/-! The canonical affine comparison on the original curve is checked
through its own scheme-theoretic affine representations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of R)}
  {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (j : V ≤ U)

/-- The actual subopen map between the affine representations factors
through the same inclusion of original open schemes. -/
theorem actualAffineSubopenMap_isoSpec_inv :
    actualAffineSubopenMap hU hV j ≫ hU.isoSpec.inv = hV.isoSpec.inv ≫ X.homOfLE j := by
  simp [actualAffineSubopenMap]

/-- Inverse image through the original affine representations commutes
with restriction to a literal smaller affine open. -/
def actualAffineSubopenPullbackSquare :
    Scheme.Modules.pullback hU.isoSpec.inv ⋙
      Scheme.Modules.pullback (actualAffineSubopenMap hU hV j) ≅
      Scheme.Modules.restrictFunctor (X.homOfLE j) ⋙ Scheme.Modules.pullback hV.isoSpec.inv :=
  Scheme.Modules.pullbackComp (actualAffineSubopenMap hU hV j) hU.isoSpec.inv ≪≫
    Scheme.Modules.pullbackCongr (actualAffineSubopenMap_isoSpec_inv hU hV j) ≪≫
    (Scheme.Modules.pullbackComp hV.isoSpec.inv (X.homOfLE j)).symm ≪≫
    Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback (X.homOfLE j)).symm
      (Scheme.Modules.pullback hV.isoSpec.inv)

namespace ActualRelativeCanonicalPointFrame

variable {x y : X} (F : ActualRelativeCanonicalPointFrame p x)
  (G : ActualRelativeCanonicalPointFrame p y) (a : U ≤ F.originalOpen) (b : U ≤ G.originalOpen)

private abbrev J := Scheme.Modules.restrictFunctor (X.homOfLE j)
private abbrev pullU := Scheme.Modules.pullback hU.isoSpec.inv
private abbrev pullV := Scheme.Modules.pullback hV.isoSpec.inv
private abbrev pullUV := Scheme.Modules.pullback (actualAffineSubopenMap hU hV j)

/-- The unaltered affine comparison of a frame on the smaller open,
read through the original affine square and successive restrictions. -/
def affineLineOnSubopenIso :
    (pullUV hU hV j).obj ((pullU hU).obj (F.lineOn a)) ≅ (pullV hV).obj (F.lineOn (j.trans a)) :=
  (actualAffineSubopenPullbackSquare hU hV j).app (F.lineOn a) ≪≫
    (pullV hV).mapIso (F.chart.framedLineOnRestrictIso F.principal a j).symm

/-- A comparison verified on the actual affine spectra is the same
comparison after restricting on the actual original open schemes. -/
theorem affineLineComparison_restrict_of_spec
    (same : (F.affineLineOnSubopenIso hU hV j a).symm ≪≫
        (pullUV hU hV j).mapIso (F.affineLineComparisonSpec G hU a b) ≪≫
        G.affineLineOnSubopenIso hU hV j b =
      F.affineLineComparisonSpec G hV (j.trans a) (j.trans b)) :
    F.chart.framedLineOnRestrictIso F.principal a j ≪≫
        (J j).mapIso (F.affineLineComparison G hU a b) ≪≫
        (G.chart.framedLineOnRestrictIso G.principal b j).symm =
      F.affineLineComparison G hV (j.trans a) (j.trans b) := by
  let c := F.affineLineComparison G hU a b
  let S := actualAffineSubopenPullbackSquare hU hV j
  have hS := S.hom.naturality c.hom
  apply Iso.ext
  apply (pullV hV).map_injective
  have hm := congrArg Iso.hom same
  simp only [affineLineOnSubopenIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, Functor.mapIso_hom, Functor.mapIso_inv, Category.assoc] at hm
  have hMapU := congrArg Iso.hom (F.affineLineComparison_mapIso G hU a b)
  have hMapV := congrArg Iso.hom
    (F.affineLineComparison_mapIso G hV (j.trans a) (j.trans b))
  simp only [Functor.mapIso_hom] at hMapU hMapV
  rw [← hMapU, ← hMapV] at hm
  change (pullUV hU hV j).map ((pullU hU).map c.hom) ≫ S.hom.app (G.lineOn b) =
    S.hom.app (F.lineOn a) ≫ (pullV hV).map ((J j).map c.hom) at hS
  let d := (G.chart.framedLineOnRestrictIso G.principal b j).inv
  have hS' := congrArg (fun t => t ≫ (pullV hV).map d) hS
  simp only [Category.assoc] at hS'
  change (pullV hV).map (F.chart.framedLineOnRestrictIso F.principal a j).hom ≫
    S.inv.app (F.lineOn a) ≫ (pullUV hU hV j).map ((pullU hU).map c.hom) ≫
    S.hom.app (G.lineOn b) ≫ (pullV hV).map d = _ at hm
  rw [hS'] at hm
  have hid := Iso.inv_hom_id_assoc (S.app (F.lineOn a))
    ((pullV hV).map ((J j).map c.hom) ≫ (pullV hV).map d)
  change S.inv.app (F.lineOn a) ≫ S.hom.app (F.lineOn a) ≫
    (pullV hV).map ((J j).map c.hom) ≫ (pullV hV).map d = _ at hid
  rw [hid] at hm
  simpa only [Iso.trans_hom, Iso.symm_hom, Functor.map_comp, Functor.mapIso_hom, Category.assoc]
    using hm

end ActualRelativeCanonicalPointFrame

variable (F : ∀ z : X, ActualRelativeCanonicalPointFrame p z)

private abbrev O (z : X) := (F z).originalOpen

/-- Compare two selected actual frames on any genuine affine subopen of
both their original frame domains. -/
def actualCanonicalAtlasTransitionOn (i k : X) {W : X.Opens} (hW : IsAffineOpen W)
    (a : W ≤ O F i) (b : W ≤ O F k) :
    SheafOfModules.unit (X.ringCatSheaf.over W) ≅ SheafOfModules.unit (X.ringCatSheaf.over W) :=
  (F k).chart.frameComparisonOver (F k).principal (F i).chart (F i).principal
    b a (F k).iso (F i).iso ((F k).affineLineComparison (F i) hW b a)

/-- The comparison of original chart frames on a fixed affine open is
the comparison for the composite of the actual chart lines. -/
theorem actualCanonicalAtlasTransitionOn_trans (i k l : X) {W : X.Opens} (hW : IsAffineOpen W)
    (a : W ≤ O F i) (b : W ≤ O F k) (c : W ≤ O F l) :
    actualCanonicalAtlasTransitionOn F k l hW b c ≪≫ actualCanonicalAtlasTransitionOn F i k hW a b =
      actualCanonicalAtlasTransitionOn F i l hW a c := by
  simp only [actualCanonicalAtlasTransitionOn,
    ActualRelativeCanonicalAffineChart.frameComparisonOver_trans,
    ActualRelativeCanonicalPointFrame.affineLineComparison_trans]

variable [X.IsSeparated]

/-- The actual canonical transition on an affine subopen is the restriction
of the transition on the pair's original intersection, when the exact
comparison has been checked on the corresponding original affine spectra. -/
theorem actualCanonicalAtlasTransition_restrict_of_spec (i k : X) {W : X.Opens}
    (hW : IsAffineOpen W) (m : W ≤ O F i ⊓ O F k)
    (same :
      let hIK := (F i).intersection_isAffine (F k)
      ((F k).affineLineOnSubopenIso hIK hW m inf_le_right).symm ≪≫
        (Scheme.Modules.pullback (actualAffineSubopenMap hIK hW m)).mapIso
          ((F k).affineLineComparisonSpec (F i) hIK inf_le_right inf_le_left) ≪≫
        (F i).affineLineOnSubopenIso hIK hW m inf_le_left =
      (F k).affineLineComparisonSpec (F i) hW (m.trans inf_le_right) (m.trans inf_le_left)) :
    actualOpenUnitIso_restrict m (actualCanonicalAtlasTransition F i k) =
      actualCanonicalAtlasTransitionOn F i k hW (m.trans inf_le_left) (m.trans inf_le_right) := by
  let hIK := (F i).intersection_isAffine (F k)
  have hspec := (F k).affineLineComparison_restrict_of_spec hIK hW m (F i)
    inf_le_right inf_le_left same
  change actualOpenUnitIso_restrict m
      ((F k).chart.frameComparisonOver (F k).principal (F i).chart (F i).principal
        inf_le_right inf_le_left (F k).iso (F i).iso
        ((F k).affineLineComparison (F i) hIK inf_le_right inf_le_left)) = _
  rw [← ActualRelativeCanonicalAffineChart.frameComparisonOver_restrict, hspec]
  rfl

end WP.AlgebraicGeometry.MarkedCurves
