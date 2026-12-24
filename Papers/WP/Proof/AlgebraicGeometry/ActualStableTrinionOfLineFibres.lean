import Papers.WP.Proof.AlgebraicGeometry.ActualComplexTrinionSmooth
import Papers.WP.Proof.AlgebraicGeometry.ActualGenusZeroTrinionMarkedFamily

/-! A proper smooth marked model with the original three-marked projective
line on each field fibre is a pointed rational stable family on the same data. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry WP.Geometry.Prestable WP.Geometry.ComponentStability
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry.NonzeroProjectiveLine
open scoped WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S Z : Scheme.{0}} (y₀ : S ⟶ Spec (CommRingCat.of ℂ))
  (p : Z ⟶ S) (b : Fin 3 → (S ⟶ Z))
  (hb : ∀ i, b i ≫ p = 𝟙 S)
  [SmoothOfRelativeDimension 1 p] [IsProper p]
  (hD : Pairwise fun i j => Disjoint (Set.range (b i)) (Set.range (b j)))
  (hAll : ∀ (L : Type) [Field L] (z : Spec (CommRingCat.of L) ⟶ S),
    Nonempty (MarkedFamilyIso (pullback.snd p z) (lineStructureMorphism L)
      (cartesianMarks p z b hb) (specialPoint L)))

private theorem projectiveLine_componentStable (L : Type) [Field L] :
    RationalComponentStable (lineStructureMorphism L) (specialPoint L) := by
  let : IrreducibleSpace (projectiveLine L) := ProjectiveLineGeometry.projectiveLine_irreducible L
  intro T hT
  have hEq : T = Set.univ := by
    simpa only [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] using hT
  subst T
  refine ⟨𝟙 _, inferInstance, Category.id_comp _, Set.range_id, ?_⟩
  have hMarked : markedSet (specialPoint L) ⊆
      componentSpecialSet (specialPoint L) Set.univ (𝟙 (projectiveLine L)) :=
    fun _ h => Or.inl h
  exact (markedSet_card_lower L _ (specialPoints_pairwise_disjoint L)).trans
    (Set.encard_le_encard hMarked)

omit [SmoothOfRelativeDimension 1 p] [IsProper p] in
include hAll in
private theorem lineFibres_geometricallyConnected : GeometricallyConnected p := by
  constructor
  intro L _ z W j k h
  let a := (hAll L z).some
  let e := h.isoPullback ≪≫ a.iso
  let : IrreducibleSpace (projectiveLine L) := ProjectiveLineGeometry.projectiveLine_irreducible L
  exact e.hom.homeomorph.connectedSpace_iff.mpr inferInstance

omit [SmoothOfRelativeDimension 1 p] [IsProper p] in
include hAll in
private theorem lineFibres_geometricallyReduced : GeometricallyReduced p := by
  constructor
  intro L _ z W j k h
  let a := (hAll L z).some
  let e := h.isoPullback ≪≫ a.iso
  let : IsIntegral (projectiveLine L) := ProjectiveLineGeometry.projectiveLine_integral L
  exact isReduced_of_isOpenImmersion e.hom

private def actualPrestableTrinion_of_lineFibres : PointedPrestableFamily S 0 3 := by
  letI : Smooth p := SmoothOfRelativeDimension.smooth 1 p
  refine {
    curve := Z
    projection := p
    proper := inferInstance
    flat := inferInstance
    lfp := inferInstance
    connected := lineFibres_geometricallyConnected p b hb hAll
    reduced := lineFibres_geometricallyReduced p b hb hAll
    geometricFibres := ?_
    marks := b
    section_eq := hb
    disjoint := hD
    smoothMarks := ?_ }
  · intro L _ z
    let a := (hAll L z).some
    let d := complexTrinionGeometricFibreIso y₀ L z
    let e := a.iso ≪≫ d.symm
    have hE : e.hom ≫ pullback.snd (complexTrinionPrestableFamily y₀).projection z =
        pullback.snd p z := by
      change (a.iso.hom ≫ d.inv) ≫ _ = _
      rw [Category.assoc, ← complexTrinionGeometricFibreIso_ground y₀ L z, d.inv_hom_id_assoc]
      exact a.hom_over
    exact prestableFieldFibre_of_iso ((complexTrinionPrestableFamily y₀).geometricFibres L z) e hE
  · intro i
    exact {
      U := Z
      j := 𝟙 _
      sectionLift := b i
      factor := Category.comp_id _
      smooth := by rw [Category.id_comp]; infer_instance }

/-- The original total scheme, projection, and ordered marks of a proper
smooth model with marked projective-line fibres define a rational stable family. -/
def actualStableTrinion_of_lineFibres : PointedRationalStableFamily S 3 where
  prestable := actualPrestableTrinion_of_lineFibres y₀ p b hb hD hAll
  componentStable L _ z := by
    let a := (hAll L z).some.symm
    exact rationalComponentStable_transport L a.iso _ _ a.marks _ _ a.hom_over
      (projectiveLine_componentStable L)

/-- The same actual model with the required finite geometric automorphism groups. -/
def actualStableMarkedTrinion_of_lineFibres : StableMarkedCurveFamily S 0 3 :=
  actualGenusZeroTrinionStableMarkedFamily (actualStableTrinion_of_lineFibres y₀ p b hb hD hAll)

end WP.AlgebraicGeometry.MarkedCurves
