import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedProjectiveBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeFibreRestrictIso
import Papers.WP.Proof.AlgebraicGeometry.PointedPrestableCartesian
/-! The actual residue fibre of the original short projective morphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

open WeierstrassProjective

variable {R : Type} [CommRing R] [IsLocalRing R]

private abbrev k := IsLocalRing.ResidueField R
private abbrev residueBase := Spec.map (CommRingCat.ofHom (algebraMap R (k (R := R))))
private abbrev residueCoefficient (c : R) := algebraMap R (k (R := R)) c

/-- The literal residue fibre of an original morphism to the short projective cubic, read
in the actual short projective cubic over the residue field. -/
def actualOnePointShortProjectiveResidueMap
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 1 1) (A B : R)
    (f : F.prestable.curve ⟶ projectiveCurve R A B)
    (hBase : f ≫ toBase R A B = F.prestable.projection) :
    (cartesianStableFamily F (residueBase (R := R))).prestable.curve ⟶
      projectiveCurve (k (R := R)) (residueCoefficient A) (residueCoefficient B) :=
  (pullback.congrHom hBase.symm (rfl : residueBase (R := R) = residueBase (R := R))).hom ≫
    actualBaseChangedRelativeMap f (toBase R A B) (residueBase (R := R)) ≫
    (projectiveCurveBaseChange R (k (R := R)) A B).inv

/-- The identified residue fibre morphism retains the original residue field projection. -/
theorem actualOnePointShortProjectiveResidueMap_toBase
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 1 1) (A B : R)
    (f : F.prestable.curve ⟶ projectiveCurve R A B)
    (hBase : f ≫ toBase R A B = F.prestable.projection) :
    actualOnePointShortProjectiveResidueMap F A B f hBase ≫
        toBase (k (R := R)) (residueCoefficient A) (residueCoefficient B) =
      (cartesianStableFamily F (residueBase (R := R))).prestable.projection := by
  let e := projectiveCurveBaseChange R (k (R := R)) A B
  have he : e.inv ≫ toBase (k (R := R)) (residueCoefficient A) (residueCoefficient B) =
      pullback.snd (toBase R A B) (residueBase (R := R)) := by
    rw [← projectiveCurveBaseChange_toBase R (k (R := R)) A B, Iso.inv_hom_id_assoc]
  rw [actualOnePointShortProjectiveResidueMap, Category.assoc, Category.assoc, he,
    actualBaseChangedRelativeMap_snd]
  change _ = pullback.snd F.prestable.projection (residueBase (R := R))
  simp only [pullback.congrHom, asIso_hom, pullback.map, pullback.lift_snd, Category.comp_id]

set_option maxHeartbeats 1150000 in
-- Both legs of the actual Cartesian square identify the original section.
/-- The literal closed-fibre map retains the actual original marked section. -/
theorem actualOnePointShortProjectiveResidueMap_mark
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 1 1) (A B : R)
    (f : F.prestable.curve ⟶ projectiveCurve R A B)
    (hBase : f ≫ toBase R A B = F.prestable.projection)
    (hMark : F.prestable.marks 0 ≫ f = mark R A B) :
    (cartesianStableFamily F (residueBase (R := R))).prestable.marks 0 ≫
      actualOnePointShortProjectiveResidueMap F A B f hBase =
        mark (k (R := R)) (residueCoefficient A) (residueCoefficient B) := by
  let u := residueBase (R := R)
  let q := F.prestable.projection
  let p := toBase R A B
  let E : projectiveCurve (k (R := R)) (residueCoefficient A) (residueCoefficient B) ≅
      pullback p u := projectiveCurveBaseChange R (k (R := R)) A B
  let G := cartesianStableFamily F u
  let σ := F.prestable.marks (0 : Fin 1)
  let τ : Spec (CommRingCat.of (k (R := R))) ⟶ pullback q u := G.prestable.marks 0
  let C := pullback.congrHom hBase.symm (rfl : u = u)
  let f₀ : pullback q u ⟶
      projectiveCurve (k (R := R)) (residueCoefficient A) (residueCoefficient B) :=
    actualOnePointShortProjectiveResidueMap F A B f hBase
  let fBC := actualBaseChangedRelativeMap f p u
  have hf : f₀ ≫ E.hom = C.hom ≫ fBC := by
    change (C.hom ≫ fBC ≫ E.inv) ≫ E.hom = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hCfst : C.hom ≫ pullback.fst (f ≫ p) u = pullback.fst q u := by
    simp only [C, pullback.congrHom, asIso_hom, pullback.map, Category.comp_id]
    exact pullback.lift_fst _ _ _
  have hCsnd : C.hom ≫ pullback.snd (f ≫ p) u = pullback.snd q u := by
    simp only [C, pullback.congrHom, asIso_hom, pullback.map, Category.comp_id]
    exact pullback.lift_snd _ _ _
  have hτ : τ ≫ pullback.fst q u = u ≫ σ :=
    cartesianMarks_fst q u F.prestable.marks F.prestable.section_eq 0
  change τ ≫ f₀ = mark (k (R := R)) (residueCoefficient A) (residueCoefficient B)
  apply (cancel_mono E.hom).mp
  rw [Category.assoc, hf]
  change τ ≫ C.hom ≫ fBC = mark (k (R := R)) (residueCoefficient A) (residueCoefficient B) ≫
    (projectiveCurveBaseChange R (k (R := R)) A B).hom
  rw [projectiveCurveBaseChange_mark]
  apply pullback.hom_ext
  · calc
      _ = τ ≫ (C.hom ≫ pullback.fst (f ≫ p) u) ≫ f := by
        simp only [Category.assoc, fBC, actualBaseChangedRelativeMap_fst]
      _ = τ ≫ pullback.fst q u ≫ f := by rw [hCfst]
      _ = u ≫ mark R A B := by rw [← Category.assoc τ, hτ, Category.assoc, hMark]
      _ = _ := (pullback.lift_fst _ _ _).symm
  · calc
      _ = τ ≫ (C.hom ≫ pullback.snd (f ≫ p) u) := by
        simp only [Category.assoc, fBC, actualBaseChangedRelativeMap_snd]
      _ = τ ≫ pullback.snd q u := by rw [hCsnd]
      _ = 𝟙 _ := G.prestable.section_eq 0
      _ = _ := (pullback.lift_snd _ _ _).symm


end WP.AlgebraicGeometry.MarkedCurves
