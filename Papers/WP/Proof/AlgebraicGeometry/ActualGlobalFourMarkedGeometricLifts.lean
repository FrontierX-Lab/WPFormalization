import Papers.WP.Proof.AlgebraicGeometry.ActualGlobalFourMarkedSmoothParameter

/-! Surjectivity on geometric points of the global projective four-marked charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.ComponentStability WP.Geometry.Prestable WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry WP.Geometry.GlobalBoundary WP.Geometry.GlobalFourMarked
open WP.Geometry.ThreePatchBase
open scoped WP.Geometry.ThreePatchBase

namespace WP.AlgebraicGeometry.MarkedCurves.FourChart

local notation "model" => globalFourMarkedStableFamily ℂ
local notation "axis" => lineStructureMorphism ℂ

variable {K : Type} [Field K]

/-- Reorder the four marked sections of the same explicit global conic family. -/
def chart (π : Equiv.Perm (Fin 4)) : StableMarkedCurveFamily (projectiveLine ℂ) 0 4 := by
  refine actualStableSelectedMarks π.toEmbedding model ?_
  intro L _ _ y
  let p := pullback.snd (model).prestable.projection y
  let t := fibreMarks (model).prestable y
  let s := fibreMarks (actualPrestableSelectedMarks π.toEmbedding model) y
  let j : MarkedFamilyIso p p s s → MarkedFamilyIso p p t t := fun a =>
    ⟨a.iso, a.hom_over, fun i => by
      obtain ⟨l, rfl⟩ := π.surjective i
      exact a.marks l⟩
  have : Finite (MarkedFamilyIso p p t t) := (model).stable L y
  exact Finite.of_injective j (fun _ _ he => MarkedFamilyIso.ext_iso (congrArg
    (fun a : MarkedFamilyIso p p t t => a.iso) he))

private theorem conic_reducible (L : Type) [Field L] :
    ¬IrreducibleSpace ↥(ProjectiveNode.conic L) := by
  intro h
  have h₁ := branch_is_component L true
  have h₂ := branch_is_component L false
  rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at h₁ h₂
  exact branch_ranges_ne L false (h₁.trans h₂.symm)

private theorem special_reducible (σ : ℂ →+* K) :
    ¬IrreducibleSpace ↥(pullback (model).prestable.projection (boundaryPoint ℂ K σ 0)) := by
  intro h
  let : IrreducibleSpace ↥(GlobalBoundary.Fibre ℂ K σ 0) := h
  let e := conicIso ℂ K σ 0
  apply conic_reducible K
  exact Function.Surjective.irreducibleSpace e.hom.continuous e.hom.homeomorph.surjective

variable {S : Scheme.{0}} (p : S ⟶ Spec (CommRingCat.of ℂ))
    (F : StableMarkedCurveFamily S 0 4)

private theorem reduced (G : StableMarkedCurveFamily S 0 4) (y : Spec (CommRingCat.of K) ⟶ S) :
    IsReduced (pullback G.prestable.projection y) := by
  have := G.prestable.reduced
  exact GeometricallyReduced.geometrically_isReduced y _ _ (IsPullback.of_hasPullback _ _)

private theorem distinct (y : Spec (CommRingCat.of K) ⟶ S) :
    Function.Injective (fibreMarks F.prestable y) := by
  intro i j e
  by_contra h
  let G := cartesianPrestableFamily F.prestable y
  have he := congrArg (fun t => t (groundPoint K)) e
  exact Set.disjoint_left.mp (G.disjoint h) ⟨groundPoint K, rfl⟩ ⟨groundPoint K, he.symm⟩

/-- Each geometric test of the original stable stack has a lift over the same field.
This covers both all ordered smooth configurations and all three boundary partitions. -/
theorem geometric_lift [IsAlgClosed K] (y : Spec (CommRingCat.of K) ⟶ S) :
    ∃ (π : Equiv.Perm (Fin 4)) (z : Spec (CommRingCat.of K) ⟶ projectiveLine ℂ),
      y ≫ p = z ≫ axis ∧
      Nonempty (cartesianStableFamily F y ⟶ cartesianStableFamily (chart π) z) := by
  let σ := (Spec.preimage (y ≫ p)).hom
  have hσ : Spec.map (CommRingCat.ofHom σ) = y ≫ p := Spec.map_preimage _
  let X := pullback F.prestable.projection y
  let g := pullback.snd F.prestable.projection y
  let s := fibreMarks F.prestable y
  have h := F.prestable.geometricFibres K y
  have hs (i : Fin 4) : s i ≫ g = 𝟙 _ := cartesianMarks_snd _ _ _ F.prestable.section_eq i
  have hred := reduced F y
  by_cases hi : IrreducibleSpace ↥X
  · obtain ⟨z, hz, he⟩ := irreducible h hs (distinct F y) σ
    exact ⟨Equiv.refl _, z, hσ.symm.trans hz.symm, he⟩
  let z := boundaryPoint ℂ K σ 0
  let r := pullback.snd (model).prestable.projection z
  let t := fibreMarks (model).prestable z
  have h' := (model).prestable.geometricFibres K z
  have ht (i : Fin 4) : t i ≫ r = 𝟙 _ := cartesianMarks_snd _ _ _ (model).prestable.section_eq i
  have hred' := reduced model z
  have : Nonempty ↥X := ⟨s 0 (groundPoint K)⟩
  have : Nonempty ↥(pullback (model).prestable.projection z) := ⟨t 0 (groundPoint K)⟩
  have : Finite (MarkedFamilyIso g g s s) := F.stable K y
  have : Finite (MarkedFamilyIso r r t t) := (model).stable K z
  obtain ⟨π, he⟩ := RationalTree.boundary_comparison h hs hi h' ht (special_reducible σ)
  refine ⟨π, z, ?_, he⟩
  change y ≫ p = (Spec.map (CommRingCat.ofHom σ) ≫ affinePoint ℂ 0) ≫ axis
  rw [Category.assoc, ProjectiveLineSections.affineZero_ground, Category.comp_id, hσ]

end WP.AlgebraicGeometry.MarkedCurves.FourChart
