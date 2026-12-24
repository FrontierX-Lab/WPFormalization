import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointNoetherianAugmentedPoleCech

/-! Global constants and the simple-pole obstruction on the original augmented complex. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open WP.AlgebraicGeometry WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus
open WP.Geometry.GroundSections

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 1 1)

private abbrev X := F.prestable.curve
private abbrev q := F.prestable.projection
private abbrev M := affineGroundStructureModuleSheaf (q F)

variable {U V : (X F).Opens} (A : ActualPolarAffineRefinement U V) (w : Γ(X F, U ⊓ V))

private abbrev D := actualPoleAugmentedCech F A w

/-- Exactness in degree zero states that the actual global sections are precisely
the constants from the actual original affine base. -/
theorem actualPoleAugmented_originalConstants_surjective (hTop : iSup A.opens = ⊤)
    (hExact : Function.Exact ((D F A w).d 0 1).hom ((D F A w).d 1 2).hom) :
    Function.Surjective (constants (q F)) := by
  intro a
  let t := actualFiniteOrderedCech_topCochain (M F) A.opens a
  let v : (actualStructureAugmentedOrderedCech (q F) A.opens).X 2 :=
    (actualPoleOrderedCycle F A w).val
  have ht : (D F A w).d 1 2 (t, 0) = 0 := by
    rw [actualCochainClassAugmentation_d_one]
    change (actualStructureAugmentedOrderedCech (q F) A.opens).d 1 2 t +
      (0 : R) • v = 0
    rw [actualStructureAugmentedOrderedCech_d_succ, zero_smul, add_zero]
    exact actualFiniteOrderedCech_topCochain_cycle (M F) A.opens a
  obtain ⟨r, hr⟩ := (hExact (t, 0)).mp ht
  change (D F A w).d 0 1 r = (t, 0) at hr
  rw [actualCochainClassAugmentation_d_zero] at hr
  change ((actualStructureAugmentedOrderedCech (q F) A.opens).d 0 1 r, (0 : R)) = (t, 0) at hr
  rw [actualStructureAugmentedOrderedCech_d_zero] at hr
  exact ⟨r, actualFiniteOrderedCech_topCochain_injective (M F) A.opens hTop
    (congrArg Prod.fst hr)⟩

local instance poleOverlapAlgebra : Algebra R Γ(X F, U ⊓ V) :=
  (affineGroundConstants (q F) (U ⊓ V)).hom.toAlgebra

/-- A scalar multiple of the supplied original cocycle is a genuine coboundary
only when that scalar is zero on the original base. -/
theorem actualPoleAugmented_scalar_eq_zero_of_boundary
    (hExact : Function.Exact ((D F A w).d 0 1).hom ((D F A w).d 1 2).hom)
    (r : R) (h : actualTwoOpenObstructionOnRefinement (M F) (actualPolarOpenPair U V)
      A.opens A.label A.refines (r • w) = 0) : r = 0 := by
  have hmem := (actualRefinedTwoOpenOrderedCocycle_mem_boundary_iff (M F)
    (actualPolarOpenPair U V) A.opens A.label A.refines (r • w)).mpr h
  obtain ⟨a, ha⟩ := hmem
  have ha' : (actualFiniteOrderedCechComplex (M F) A.opens).d 0 1 a =
      r • (actualPoleOrderedCycle F A w).val := by
    change _ = (actualRefinedTwoOpenOrderedCocycle (M F) (actualPolarOpenPair U V)
      A.opens A.label A.refines (r • w)).val at ha
    rwa [map_smul] at ha
  let C := actualStructureAugmentedOrderedCech (q F) A.opens
  let v : C.X 2 := (actualPoleOrderedCycle F A w).val
  have ha'' : C.d 1 2 a = r • v := by
    dsimp only [C]
    rw [actualStructureAugmentedOrderedCech_d_succ]
    exact ha'
  have hz : (D F A w).d 1 2 (-a, r) = 0 := by
    rw [actualCochainClassAugmentation_d_one]
    change C.d 1 2 (-a) + r • v = 0
    rw [map_neg, ha'', neg_add_cancel]
  obtain ⟨z, hz'⟩ := (hExact (-a, r)).mp hz
  change (D F A w).d 0 1 z = (-a, r) at hz'
  rw [actualCochainClassAugmentation_d_zero] at hz'
  exact (congrArg Prod.snd hz').symm

end WP.AlgebraicGeometry.MarkedCurves
