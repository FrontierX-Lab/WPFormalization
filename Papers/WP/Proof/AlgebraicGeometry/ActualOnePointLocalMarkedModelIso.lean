import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedComplementMorphismRestrictIso
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointLocalShortMapFromResidue
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedProjectiveBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualCartesianSectionComplements
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeMorphismRestrictBaseChange

/-! A marked short morphism with the actual affine chart identification is an isomorphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves

open WeierstrassProjective

variable {R : Type} [CommRing R] [IsLocalRing R]

private abbrev R₀ := IsLocalRing.ResidueField R
private abbrev residueMap := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))

variable [CharZero (R₀ (R := R))]

set_option maxHeartbeats 2600000 in
-- The marked residue complement comparison uses the two actual Cartesian squares.
/-- Over the original local base, the actual map to the short model is an
isomorphism once it preserves the original mark and identifies the original affine
complement. The required residue comparison is the pullback of that original equality. -/
theorem actualOnePointLocal_markedModel_isIso
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 1 1) (A B : R)
    (f : F.prestable.curve ⟶ projectiveCurve R A B)
    (hBase : f ≫ toBase R A B = F.prestable.projection)
    (hMark : F.prestable.marks 0 ≫ f = mark R A B)
    (U : F.prestable.curve.Opens)
    (hU : (U : Set F.prestable.curve) = (Set.range (F.prestable.marks 0))ᶜ)
    (e : U.toScheme ≅ (chartOpen R A B 2).toScheme)
    (hRestrict : U.ι ≫ f = e.hom ≫ (chartOpen R A B 2).ι) : IsIso f := by
  let I := residueMap (R := R)
  let k := R₀ (R := R)
  let A₀ := algebraMap R k A
  let B₀ := algebraMap R k B
  let G := cartesianStableFamily F I
  let q := toBase R A B
  let Z := chartOpen R A B 2
  let Z₀ := chartOpen k A₀ B₀ 2
  let f₀ : G.prestable.curve ⟶ projectiveCurve k A₀ B₀ :=
    actualOnePointShortProjectiveResidueMap F A B f hBase
  let E := projectiveCurveBaseChange R k A B
  let C := pullback.congrHom hBase.symm (rfl : I = I)
  let rX := pullback.fst F.prestable.projection I
  let rY := E.hom ≫ pullback.fst q I
  let g := actualBaseChangedRelativeMap f q I
  have hSquare : IsPullback f₀ C.hom E.hom g := IsPullback.of_vert_isIso ⟨by
    change (C.hom ≫ g ≫ E.inv) ≫ E.hom = C.hom ≫ g
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩
  have hX : C.hom ≫ pullback.fst (f ≫ q) I = rX := by
    simp [C, rX, q, pullback.congrHom]
  have hCartesian : IsPullback f₀ rX rY f := by
    simpa only [hX, rY] using hSquare.paste_vert (isPullback_actualBaseChangedRelativeMap f q I)
  have hComplement : (Z : Set (projectiveCurve R A B)) = (Set.range (mark R A B))ᶜ := by
    rw [range_mark_eq_complement_affineChart R A B, compl_compl]
  have hPreimage := actualMarkedComplement_preimage (F.prestable.marks 0) (mark R A B) f
    hMark U Z hU hComplement e hRestrict
  have hIso : IsIso (f ∣_ Z) := actualMarkedComplement_restrict_isIso (F.prestable.marks 0)
    (mark R A B) f hMark U Z hU hComplement e hRestrict
  have hComparison : rY ⁻¹ᵁ Z = Z₀ := projectiveCurveBaseChange_preimage_affineChart R k A B
  have hFieldIso : IsIso (f₀ ∣_ Z₀) := hComparison ▸
    actualMorphismRestrict_isIso_of_isPullback hCartesian Z hIso
  let := hFieldIso
  let U₀ := f₀ ⁻¹ᵁ Z₀
  let e₀ := asIso (f₀ ∣_ Z₀)
  have hSource : U₀ = rX ⁻¹ᵁ U := by
    change f₀ ⁻¹ᵁ Z₀ = rX ⁻¹ᵁ U
    rw [← hComparison, ← Scheme.Hom.comp_preimage, hCartesian.w,
      Scheme.Hom.comp_preimage, hPreimage]
  have hSourceMark : Set.range (G.prestable.marks 0) = rX ⁻¹' Set.range (F.prestable.marks 0) :=
    actualCartesianMark_range F.prestable.projection I F.prestable.marks F.prestable.section_eq 0
  have hU₀ : (U₀ : Set G.prestable.curve) = (Set.range (G.prestable.marks 0))ᶜ := by
    rw [hSource]
    change rX ⁻¹' (U : Set F.prestable.curve) = _
    rw [hU, Set.preimage_compl, ← hSourceMark]
  have hNonempty : (U₀ : Set G.prestable.curve).Nonempty := by
    let : IsDomain (zChartAlgebra A₀ B₀) := zChartAlgebra_isDomain k A₀ B₀
    let d := zChartEquiv k A₀ B₀
    let : IsDomain (chartRing k A₀ B₀ 2) := Function.Injective.isDomain d.toRingHom d.injective
    let E₀ := Proj.basicOpenIsoSpec (grading k A₀ B₀) (variableClass k A₀ B₀ 2)
      (variableClass_degree_one k A₀ B₀ 2) Nat.zero_lt_one
    let z : Spec (CommRingCat.of (chartRing k A₀ B₀ 2)) := Classical.choice inferInstance
    let x := e₀.inv (E₀.inv z)
    exact ⟨x.val, x.property⟩
  exact actualOnePointShortProjectiveMap_isIso_of_local_residueMarkedComplement F A B f hBase
    U₀ hU₀ hNonempty e₀ (morphismRestrict_ι f₀ Z₀).symm

end WP.AlgebraicGeometry.MarkedCurves
