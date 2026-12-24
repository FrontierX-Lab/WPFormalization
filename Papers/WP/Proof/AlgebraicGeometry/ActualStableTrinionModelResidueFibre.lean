import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedModelScalarRefinement
import Papers.WP.Proof.AlgebraicGeometry.ActualStableTrinionSmoothFibres
import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionLocalTrivializationDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualOriginalRelativeTrinionFamily

/-! The actual marked fibres of a scalar model are already the classified
projective line at the images of the original base points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T X Y : Scheme.{0}} {n : ℕ}

/-- The literal scalar comparison of the two Cartesian projections
induces the usual ordered marked isomorphism. -/
def actualMarkedIso_from_scalarComparison (q : T ⟶ S) (p : Y ⟶ S) (g : X ⟶ T)
    (E : X ≅ pullback q p) (hE : E.hom ≫ pullback.fst _ _ = g)
    (a : Fin n → (T ⟶ X)) (ha : ∀ i, a i ≫ g = 𝟙 _)
    (b : Fin n → (S ⟶ Y)) (hb : ∀ i, b i ≫ p = 𝟙 _)
    (hRead : ∀ i, a i ≫ E.hom ≫ pullback.snd _ _ = q ≫ b i) :
    MarkedFamilyIso g (pullback.snd p q) a (cartesianMarks p q b hb) where
  iso := E ≪≫ pullbackSymmetry q p
  hom_over := by rw [Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_snd, hE]
  marks i := by
    apply pullback.hom_ext
    · simp only [Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_fst, hRead,
        cartesianMarks_fst]
    · simp only [Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_snd,
        cartesianMarks_snd]
      rw [← Category.assoc (a i) E.hom, Category.assoc, hE, ha]

/-- Every actual model fibre at a field-valued point coming from the
original base is the line with its ordered marks. -/
theorem actualStableTrinionScalarModel_fieldFibre_markedIso {Y : Scheme.{0}}
    (y : T ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily T 0 3)
    (q : T ⟶ S) (p : Y ⟶ S) (E : F.prestable.curve ≅ pullback q p)
    (hE : E.hom ≫ pullback.fst _ _ = F.prestable.projection)
    (b : Fin 3 → (S ⟶ Y)) (hb : ∀ i, b i ≫ p = 𝟙 _)
    (hRead : ∀ i, F.prestable.marks i ≫ E.hom ≫ pullback.snd _ _ = q ≫ b i)
    (L : Type) [Field L] (r : Spec (CommRingCat.of L) ⟶ T) :
    Nonempty (MarkedFamilyIso (pullback.snd p (r ≫ q)) (lineStructureMorphism L)
      (cartesianMarks p (r ≫ q) b hb) (specialPoint L)) := by
  let A := actualMarkedIso_from_scalarComparison q p F.prestable.projection E hE
    F.prestable.marks F.prestable.section_eq b hb hRead
  let B := A.cartesian r F.prestable.section_eq (cartesianMarks_snd p q b hb)
  let C := B.trans (iteratedCartesianMarkedIso p q r b hb)
  exact ⟨C.symm.trans (actualStableTrinionFibre_markedIso_unique y F L r).default⟩

/-- A marked fibre which becomes the original line under a field
extension is already the original ordered line over its own field. -/
theorem actualMarkedLineIso_descend_fieldExtension (K L : Type) [Field K] [Field L]
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of ℂ))
    (u : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
    (r : Y ⟶ Spec (CommRingCat.of K))
    (a : Fin 3 → (Spec (CommRingCat.of K) ⟶ Y)) (ha : ∀ i, a i ≫ r = 𝟙 _)
    (H : MarkedFamilyIso (pullback.snd r u) (lineStructureMorphism L)
      (cartesianMarks r u a ha) (specialPoint L)) :
    Nonempty (MarkedFamilyIso r (lineStructureMorphism K) a (specialPoint K)) := by
  let G := originalRelativeTrinionRationalStableFamily y
  let B := (actualGenusZeroTrinionFibre_markedIso_unique G L u).default
  have _ : Flat u := by
    obtain ⟨f, rfl⟩ := Spec.map_surjective u
    exact (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
      (RingHom.Flat.of_isField (Field.toIsField K) f.hom)
  have _ : Surjective u := ⟨fun z ↦ ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ z⟩⟩
  obtain ⟨D, _, _⟩ := actualTrinionMarkedIsomorphism_descend_fpqc ℂ y r a ha u
    (H.trans B.symm)
  exact ⟨D.trans (actualGenusZeroTrinionOverField_markedIso_unique K G).default⟩

/-- The marked residue fibre of a scalar model is the original line at
every point in the literal image of the original base. -/
theorem actualStableTrinionScalarModel_residueFibre_markedIso {Y : Scheme.{0}}
    (yS : S ⟶ Spec (CommRingCat.of ℂ))
    (y : T ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily T 0 3)
    (q : T ⟶ S) (p : Y ⟶ S) (E : F.prestable.curve ≅ pullback q p)
    (hE : E.hom ≫ pullback.fst _ _ = F.prestable.projection)
    (b : Fin 3 → (S ⟶ Y)) (hb : ∀ i, b i ≫ p = 𝟙 _)
    (hRead : ∀ i, F.prestable.marks i ≫ E.hom ≫ pullback.snd _ _ = q ≫ b i) (x : T) :
    let K := S.residueField (q x)
    let z := S.fromSpecResidueField (q x)
    Nonempty (MarkedFamilyIso (pullback.snd p z) (lineStructureMorphism K)
      (cartesianMarks p z b hb) (specialPoint K)) := by
  intro K z
  let L := T.residueField x
  let u := Spec.map (q.residueFieldMap x)
  let r := T.fromSpecResidueField x
  obtain ⟨C⟩ := actualStableTrinionScalarModel_fieldFibre_markedIso y F q p E hE b hb hRead L r
  have h : u ≫ z = r ≫ q := q.SpecMap_residueFieldMap_fromSpecResidueField x
  have C' : MarkedFamilyIso (pullback.snd p (u ≫ z)) (lineStructureMorphism L)
      (cartesianMarks p (u ≫ z) b hb) (specialPoint L) := h.symm ▸ C
  exact actualMarkedLineIso_descend_fieldExtension K L (z ≫ yS) u (pullback.snd p z)
    (cartesianMarks p z b hb) (cartesianMarks_snd p z b hb)
    ((iteratedCartesianMarkedIso p z u b hb).trans C')

end WP.AlgebraicGeometry.MarkedCurves
