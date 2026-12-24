import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteCurveComponentOverlaps
import Papers.WP.Proof.AlgebraicGeometry.ActualRationalComponentDefectGlobalBranches
import Papers.WP.Proof.AlgebraicGeometry.ActualIrreducibleTrinionFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionBranchRank

/-! Every actual rational stable three-pointed genus-zero field fibre is
irreducible and has its unique original marked projective normalization. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry WP.Geometry.Prestable WP.Geometry.ComponentStability
open WP.Geometry.ProjectiveLineSpecialPoints WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.MarkedCurves

/-- Irreducibility on the actual reduced field fibre. The independent
branch budget follows from its own degree-one structural cohomology. -/
theorem actual_genusZero_rationalStable_trinion_irreducible {K : Type} [Field K]
    {X : Scheme.{0}} [IsReduced X] {q : X ⟶ Spec (CommRingCat.of K)}
    {s : Fin 3 → (Spec (CommRingCat.of K) ⟶ X)}
    (h : PrestableFieldFibre q 0) (hStable : RationalComponentStable q s) :
    IrreducibleSpace ↥X := by
  obtain ⟨hComponents,hOverlap,hClosed⟩ := actual_prestable_fibre_finite_componentOverlaps h
  let : Finite (IrreducibleComponent X) := hComponents
  let : Finite ↥(irreducibleComponentOverlap X) := hOverlap.to_subtype
  let x := s 0 (groundPoint K)
  have hx : x ∈ ⋃₀ irreducibleComponents ↥X := by
    rw [sUnion_irreducibleComponents]
    exact Set.mem_univ _
  obtain ⟨Z,hZ,_⟩ := hx
  let : Nonempty (IrreducibleComponent X) := ⟨⟨Z,hZ⟩⟩
  have hBudget := actualTrinionBranchRankBudget
    (actualRationalComponentDefectGlobalConstants hStable)
    (actualRationalComponentDefectGlobalConstants_surjective hStable h)
    (actualRationalComponentDefectGlobalConstants_one hStable)
    (actualRationalComponentExtraBranchGlobalSections hStable hOverlap hClosed)
    (actualRationalComponentExtraBranchGlobalSections_injective hStable hOverlap hClosed)
  exact actual_trinion_irreducible_of_extraBranch_budget q s hStable hBudget

section FieldFibres

variable {S : Scheme.{0}} (F : PointedRationalStableFamily S 3)
  (K : Type) [Field K] (y : Spec (CommRingCat.of K) ⟶ S)

local notation "X" => pullback F.prestable.projection y
local notation "p" => pullback.snd F.prestable.projection y
local notation "s" => fibreMarks F.prestable y

/-- The unique marked isomorphism on each original geometric field fibre
is unconditional for an actual stable rational three-pointed family. -/
@[instance_reducible] def actualGenusZeroTrinionFibre_markedIso_unique :
    Unique (MarkedFamilyIso p (lineStructureMorphism K) s (specialPoint K)) := by
  let : GeometricallyReduced F.prestable.projection := F.prestable.reduced
  let : IsReduced X := GeometricallyReduced.geometrically_isReduced y _ _
    (IsPullback.of_hasPullback _ _)
  let : IrreducibleSpace ↥X := actual_genusZero_rationalStable_trinion_irreducible
    (F.prestable.geometricFibres K y) (F.componentStable K y)
  exact actualIrreducibleTrinionFibre_markedIso_unique F K y

end FieldFibres

/-- Every actual stable rational three-marked family is smooth over its
whole base by the classification of its actual residue-field fibres. -/
theorem actualGenusZeroTrinionFamily_smooth {S : Scheme.{0}}
    (F : PointedRationalStableFamily S 3) : Smooth F.prestable.projection := by
  let : Flat F.prestable.projection := F.prestable.flat
  let : LocallyOfFinitePresentation F.prestable.projection := F.prestable.lfp
  apply Smooth.of_smooth_fiberToSpecResidueField
  intro x
  let K := S.residueField x
  let y := S.fromSpecResidueField x
  let a := (actualGenusZeroTrinionFibre_markedIso_unique F K y).default
  change Smooth (pullback.snd F.prestable.projection y)
  rw [← a.hom_over]
  let : Smooth (lineStructureMorphism K) := originalProjectiveLine_smooth K
  infer_instance

/-- The absolute actual family over a field is identified uniquely with
the original projective line and its three ordered marks. -/
@[instance_reducible] def actualGenusZeroTrinionOverField_markedIso_unique
    (K : Type) [Field K] (F : PointedRationalStableFamily (Spec (CommRingCat.of K)) 3) :
    Unique (MarkedFamilyIso F.prestable.projection (lineStructureMorphism K)
      F.prestable.marks (specialPoint K)) := by
  let S := Spec (CommRingCat.of K)
  let p := F.prestable.projection
  let e : MarkedFamilyIso (pullback.snd p (𝟙 S)) p
      (fibreMarks F.prestable (𝟙 S)) F.prestable.marks :=
    ⟨asIso (pullback.fst p (𝟙 S)),
      pullback.condition.trans (Category.comp_id _),
      fun i => (pullback.lift_fst _ _ _).trans (Category.id_comp _)⟩
  let U := actualGenusZeroTrinionFibre_markedIso_unique F K (𝟙 S)
  refine { default := e.symm.trans U.default, uniq := ?_ }
  intro b
  have h := U.uniq (e.trans b)
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  calc
    _ = e.iso.inv ≫ (e.trans b).iso.hom := by
      change b.iso.hom = e.iso.inv ≫ e.iso.hom ≫ b.iso.hom
      rw [e.iso.inv_hom_id_assoc]
    _ = _ := congrArg (fun a => e.iso.inv ≫ a.iso.hom) h

end WP.AlgebraicGeometry.MarkedCurves
