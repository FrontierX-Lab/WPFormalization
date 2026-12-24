import Papers.WP.Proof.AlgebraicGeometry.ActualStableSelectedSingleRelabel
import Papers.WP.Proof.AlgebraicGeometry.ActualSelectedStableOpenRepresentation
import Papers.WP.Proof.AlgebraicGeometry.ActualFourMarkedProjectiveRepresentation

/-! Iterating the smooth marked complement of the universal curve of a represented locus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.SelectedChart

open StableMarkedFamilyOver NodalFreshMark

local notation "ground" => Spec (CommRingCat.of ℂ)
open WP.Geometry WP.Geometry.ProjectiveLineRigidity WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveNodeComponents
private abbrev Objects (g n : ℕ) := StableMarkedFamilyOver ground g n

variable {g n m : ℕ} {i : Fin m ↪ Fin n} {Y : Objects g n}

/-- The starting parameter is the entire projective line. -/
def fourModel : StableMarkedFamilyOver ground 0 4 := by
  let : IsProper (lineStructureMorphism ℂ) := lineStructure_proper ℂ
  exact ⟨projectiveLine ℂ, LocallyOfFiniteType.isLocallyNoetherian (lineStructureMorphism ℂ),
    lineStructureMorphism ℂ, globalFourMarkedStableFamily ℂ⟩

theorem projective_single : Single (Function.Embedding.refl _) fourModel := by
  apply Single.start
  · let : IsProper (lineStructureMorphism ℂ) := lineStructure_proper ℂ
    exact inferInstanceAs (LocallyOfFinitePresentation (lineStructureMorphism ℂ))
  exact fun p F => FourChart.projective_representation p F

/-- Each ordered four-subtuple of labels gives an explicit configuration scheme
on the universal conic, including the nodal fibres. -/
theorem four_subset (j : Fin 4 ↪ Fin n) :
    ∃ Z : StableMarkedFamilyOver ground 0 n, Single j Z :=
  projective_single.iterate_any j

/-- The locus where four prescribed labels suffice for stability is represented
by an open immersion on every test scheme. -/
theorem four_subset_open (hn : 4 ≤ n) (j : Fin 4 ↪ Fin n) :
    ∃ Z : StableMarkedFamilyOver ground 0 n,
      LocallyOfFinitePresentation Z.ground ∧ StaysStable j Z.family ∧
      ∀ {T : Scheme.{0}} (q : T ⟶ ground) (D : StableMarkedCurveFamily T 0 n),
        ∃ P : Over (pullback q Z.ground),
          Nonempty ((actualStableChartComparison q Z.ground D Z.family).obj.RepresentableBy P) ∧
          let p := P.hom ≫ pullback.fst q Z.ground
          IsOpenImmersion p ∧ Etale p ∧ (StaysStable j D → IsIso p) ∧
            ∀ {V : Scheme.{0}} (s : V ⟶ T),
              StaysStable j (cartesianStableFamily D s) ↔ Set.range s ⊆ Set.range p := by
  obtain ⟨Z, h⟩ := four_subset j
  exact ⟨Z, h.presented, h.stable, fun q D => h.represents (by omega) q D⟩

end WP.AlgebraicGeometry.MarkedCurves.SelectedChart
