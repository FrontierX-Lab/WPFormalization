import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteStageNodalChartCover
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedFibreAlgebraicFieldChange
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalComponentDimension
import Papers.WP.Proof.AlgebraicGeometry.ActualStableTrinionModelResidueFibre
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Papers.WP.Proof.AlgebraicGeometry.ActualReducedClosedImmersionRange
import Papers.WP.Proof.AlgebraicGeometry.PointedPrestableCartesian
import Mathlib.FieldTheory.AlgebraicClosure

/-! The actual field-valued fibres of an original stable curve's scalar model
retain the genus and connectedness at every point coming from the original base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

set_option maxHeartbeats 1000000 in
-- The proof compares actual fibres and the reduced closed component after field extension.
/-- A nonempty proper field fibre with actual nodal charts over every
field-valued point has Krull dimension exactly one. -/
theorem actualProperNodalFieldFibre_dimension_eq_one
    {X S : Scheme.{0}} (p : X ⟶ S) [IsProper p] (hp : HasActualNodalFieldFibres p)
    {K : Type} [Field K] (y : Spec (CommRingCat.of K) ⟶ S)
    [Nonempty ↥(pullback p y)] : topologicalKrullDim ↥(pullback p y) = 1 := by
  let L := AlgebraicClosure K
  let b := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let Z := pullback p (b ≫ y)
  let q := pullback.snd p (b ≫ y)
  let f := actualFibreFieldProjection (L := L) p y
  have hB : Surjective b := ⟨fun x => ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ x⟩⟩
  let : Surjective f :=
    MorphismProperty.of_isPullback (actualFibreFieldProjection_isPullback (L := L) p y).flip hB
  let z : Z := (f.surjective (Nonempty.some inferInstance)).choose
  let I : Z.IdealSheafData := vanishingIdeal
    ⟨irreducibleComponent z, isClosed_irreducibleComponent⟩
  let : IsProper q := inferInstance
  let : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian q
  let : CompactSpace ↥Z := QuasiCompact.compactSpace_of_compactSpace q
  let : IsNoetherian Z := ⟨⟩
  let hN : AtWorstNodal q := hp L (b ≫ y)
  let : IsReduced Z := atWorstNodal_isReduced q hN
  let : IsReduced I.subscheme := vanishingIdeal_subscheme_isReduced _
  have hI : Set.range I.subschemeι ∈ irreducibleComponents Z :=
    I.range_subschemeι.symm ▸ irreducibleComponent_mem_irreducibleComponents z
  have hDim := actualNodal_closedComponent_dimension_eq_one q hN I.subschemeι hI
  have hOne : 1 ≤ topologicalKrullDim Z :=
    hDim ▸ I.subschemeι.isClosedEmbedding.isInducing.topologicalKrullDim_le
  have hZ : topologicalKrullDim Z = 1 :=
    le_antisymm (WP.AlgebraicGeometry.actualNodalCurve_dimensionLeOne q hN) hOne
  exact (actualFibreDimension_algebraicFieldChange (L := L) p y).symm.trans hZ

private theorem actualScalarModel_fieldFibreIso {S T X Y : Scheme.{0}}
    (f : X ⟶ T) (q : T ⟶ S) (p : Y ⟶ S)
    (E : X ≅ pullback q p) (hE : E.hom ≫ pullback.fst _ _ = f)
    {K : Type} [Field K] (v : Spec (CommRingCat.of K) ⟶ T) :
    ∃ e : pullback f v ≅ pullback p (v ≫ q), e.hom ≫ pullback.snd _ _ = pullback.snd f v := by
  let E' := E ≪≫ pullbackSymmetry q p
  have hE' : E'.hom ≫ pullback.snd p q = f := by simpa [E'] using hE
  let e' := asIso (pullback.map f v (pullback.snd p q) v E'.hom (𝟙 _) (𝟙 _)
    (by simpa only [Category.comp_id] using hE'.symm) (by simp))
  have he' : e'.hom ≫ pullback.snd (pullback.snd p q) v = pullback.snd f v := by
    simp [e', pullback.map]
  exact ⟨e' ≪≫ iteratedPullbackIso p q v, by simp only [Iso.trans_hom, Category.assoc,
    iteratedPullbackIso_snd, he']⟩

private theorem exists_actualScalarModel_fieldPointLift {S T : Scheme.{0}}
    (q : T ⟶ S) {K : Type} [Field K] (y : Spec (CommRingCat.of K) ⟶ S)
    (hy : y (IsLocalRing.closedPoint K) ∈ Set.range q) :
    ∃ (L : Type) (hL : Field L),
      letI := hL
      ∃ (a : Spec (CommRingCat.of L) ⟶ T) (b : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K)),
        a ≫ q = b ≫ y := by
  obtain ⟨x, hx⟩ := hy
  obtain ⟨z, _, _⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := q) (g := y) x (IsLocalRing.closedPoint K) hx
  let Z := pullback q y
  let v := Z.fromSpecResidueField z
  refine ⟨Z.residueField z, inferInstance, v ≫ pullback.fst q y, v ≫ pullback.snd q y, ?_⟩
  simp only [Category.assoc, pullback.condition]

set_option maxHeartbeats 1000000 in
-- The proof checks actual Cartesian maps and native H¹ under field extension.
/-- The actual scalar model has connected field-valued fibres of the
original genus over every point in the image of the original base. -/
theorem actualStableScalarModel_prestableFieldFibre_at_image
    {S T Y : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily T g n)
    (q : T ⟶ S) (p : Y ⟶ S) [IsProper p] (hp : HasActualNodalFieldFibres p)
    (E : F.prestable.curve ≅ pullback q p)
    (hE : E.hom ≫ pullback.fst _ _ = F.prestable.projection)
    {K : Type} [Field K] (y : Spec (CommRingCat.of K) ⟶ S)
    (hy : y (IsLocalRing.closedPoint K) ∈ Set.range q) :
    ConnectedSpace ↥(pullback p y) ∧ Nonempty (PrestableFieldFibre (pullback.snd p y) g) := by
  obtain ⟨L, hL, a, b, hab⟩ := exists_actualScalarModel_fieldPointLift q y hy
  let : Field L := hL
  obtain ⟨u, hr⟩ := actualScalarModel_fieldFibreIso F.prestable.projection q p E hE a
  let u' := u ≪≫ pullback.congrHom rfl hab
  have hOver : u'.hom ≫ pullback.snd p (b ≫ y) = pullback.snd F.prestable.projection a := by
    simp [u', pullback.congrHom, hr]
  have hF : PrestableFieldFibre (pullback.snd p (b ≫ y)) g :=
    prestableFieldFibre_of_iso (F.prestable.geometricFibres L a) u'.symm (by
      change u'.inv ≫ pullback.snd F.prestable.projection a = _
      rw [← hOver, u'.inv_hom_id_assoc])
  let : GeometricallyConnected F.prestable.projection := F.prestable.connected
  let hConn : ConnectedSpace ↥(pullback F.prestable.projection a) :=
    pullback_of_geometrically GeometricallyConnected.geometrically_connectedSpace L a
  let : ConnectedSpace ↥(pullback p (b ≫ y)) := u'.hom.homeomorph.connectedSpace_iff.mp hConn
  let bRing : CommRingCat.of K ⟶ CommRingCat.of L := Spec.preimage b
  let : Algebra K L := bRing.hom.toAlgebra
  have hb : Spec.map (CommRingCat.ofHom (algebraMap K L)) = b := by
    rw [RingHom.algebraMap_toAlgebra]
    exact Spec.map_preimage b
  let f := actualFibreFieldProjection (L := L) p y
  have hs : Surjective (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
    ⟨fun w => ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ w⟩⟩
  let : Surjective f :=
    MorphismProperty.of_isPullback (actualFibreFieldProjection_isPullback (L := L) p y).flip hs
  let : ConnectedSpace ↥(pullback p (Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ y)) :=
    hb.symm ▸ (inferInstance : ConnectedSpace ↥(pullback p (b ≫ y)))
  let hConn' : ConnectedSpace ↥(pullback p y) := f.surjective.connectedSpace f.continuous
  let : ConnectedSpace ↥(pullback p y) := hConn'
  have hF'' : PrestableFieldFibre (pullback.snd p
      (Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ y)) g := hb.symm ▸ hF
  let hH1 := actualProperFibreGenusData_fieldChange (L := L) p y
  exact ⟨hConn', ⟨{
    proper := inferInstance
    dimension := actualProperNodalFieldFibre_dimension_eq_one p hp y
    constants := actualProperFibreConstants_of_fieldChange (L := L) p y hF''.constants
    finiteH1 := hH1.1.mp hF''.finiteH1
    genus := hH1.2.symm.trans hF''.genus
    nodal := hp K y }⟩⟩

private theorem markedFamilyIso_cartesian_injective_fpqc {S T X Y : Scheme.{0}} {n : ℕ}
    (v : T ⟶ S) [Flat v] [Surjective v] [QuasiCompact v]
    (p : X ⟶ S) (q : Y ⟶ S) (a : Fin n → (S ⟶ X)) (b : Fin n → (S ⟶ Y))
    (ha : ∀ i, a i ≫ p = 𝟙 _) (hb : ∀ i, b i ≫ q = 𝟙 _) :
    Function.Injective (fun u : MarkedFamilyIso p q a b => u.cartesian v ha hb) := by
  intro k l h
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  apply (cancel_epi (pullback.fst p v)).mp
  simpa only [MarkedFamilyIso.cartesian_hom_fst] using
    congrArg (fun u => u.iso.hom ≫ pullback.fst q v) h

set_option maxHeartbeats 1500000 in
-- Two actual Cartesian comparisons retain the ordered sections over the common field.
/-- The original stable model fibre over the image of the original base
has finitely many actual marked automorphisms. -/
theorem actualStableScalarModel_finiteMarkedAutomorphisms_at_image
    {S T Y : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily T g n)
    (q : T ⟶ S) (p : Y ⟶ S)
    (E : F.prestable.curve ≅ pullback q p)
    (hE : E.hom ≫ pullback.fst _ _ = F.prestable.projection)
    (m : Fin n → (S ⟶ Y)) (hm : ∀ i, m i ≫ p = 𝟙 _)
    (hRead : ∀ i, F.prestable.marks i ≫ E.hom ≫ pullback.snd _ _ = q ≫ m i)
    {K : Type} [Field K] (y : Spec (CommRingCat.of K) ⟶ S)
    (hy : y (IsLocalRing.closedPoint K) ∈ Set.range q) :
    Finite (MarkedFamilyIso (pullback.snd p y) (pullback.snd p y)
      (cartesianMarks p y m hm) (cartesianMarks p y m hm)) := by
  obtain ⟨L, hL, a, b, hab⟩ := exists_actualScalarModel_fieldPointLift q y hy
  let : Field L := hL
  let L' := AlgebraicClosure L
  let c := Spec.map (CommRingCat.ofHom (algebraMap L L'))
  let a' := c ≫ a
  let b' := c ≫ b
  have hab' : a' ≫ q = b' ≫ y := by simp only [a', b', Category.assoc, hab]
  let A := actualMarkedIso_from_scalarComparison q p F.prestable.projection E hE
    F.prestable.marks F.prestable.section_eq m hm hRead
  let B := (A.cartesian a' F.prestable.section_eq (cartesianMarks_snd p q m hm)).trans
    (iteratedCartesianMarkedIso p q a' m hm)
  have hFin : Finite (MarkedFamilyIso (pullback.snd p (a' ≫ q)) (pullback.snd p (a' ≫ q))
      (cartesianMarks p (a' ≫ q) m hm) (cartesianMarks p (a' ≫ q) m hm)) := by
    have hStable := F.stable L' a'
    let s := cartesianMarks F.prestable.projection a' F.prestable.marks F.prestable.section_eq
    change Finite (MarkedFamilyIso (pullback.snd F.prestable.projection a')
      (pullback.snd F.prestable.projection a') s s) at hStable
    let : Finite (MarkedFamilyIso (pullback.snd F.prestable.projection a')
        (pullback.snd F.prestable.projection a') s s) := hStable
    exact Finite.of_injective B.automorphismEquiv.symm B.automorphismEquiv.symm.injective
  let : Finite (MarkedFamilyIso (pullback.snd p (b' ≫ y)) (pullback.snd p (b' ≫ y))
      (cartesianMarks p (b' ≫ y) m hm) (cartesianMarks p (b' ≫ y) m hm)) := hab' ▸ hFin
  let V := iteratedCartesianMarkedIso p y b' m hm
  let : Finite (MarkedFamilyIso (pullback.snd (pullback.snd p y) b')
      (pullback.snd (pullback.snd p y) b')
      (cartesianMarks (pullback.snd p y) b' (cartesianMarks p y m hm) (cartesianMarks_snd p y m hm))
      (cartesianMarks (pullback.snd p y) b' (cartesianMarks p y m hm)
        (cartesianMarks_snd p y m hm))) :=
    Finite.of_injective V.automorphismEquiv V.automorphismEquiv.injective
  have hbFlat : Flat b' := by
    obtain ⟨f, h⟩ := Spec.map_surjective b'
    rw [← h]
    exact (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
      (RingHom.Flat.of_isField (Field.toIsField K) f.hom)
  let : Flat b' := hbFlat
  let : Surjective b' := ⟨fun z => ⟨IsLocalRing.closedPoint L', Subsingleton.elim _ z⟩⟩
  let : QuasiCompact b' := by
    obtain ⟨f, h⟩ := Spec.map_surjective b'
    rw [← h]
    infer_instance
  exact Finite.of_injective _
    (markedFamilyIso_cartesian_injective_fpqc b' (pullback.snd p y) (pullback.snd p y)
      (cartesianMarks p y m hm) (cartesianMarks p y m hm)
      (cartesianMarks_snd p y m hm) (cartesianMarks_snd p y m hm))

end WP.AlgebraicGeometry.MarkedCurves
