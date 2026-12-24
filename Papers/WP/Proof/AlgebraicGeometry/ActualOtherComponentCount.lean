import Papers.WP.Proof.AlgebraicGeometry.ActualClosedRestOfCurveComponent
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.SetTheory.Cardinal.Finite

/-! Removing one actual irreducible component from the finite closed union
strictly decreases the number of original irreducible components. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.ComponentStability

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} [IsNoetherian X]

/-- Each irreducible component of the original remaining closed part
maps onto an old component distinct from the removed component. -/
theorem actualOtherComponents_image_irreducibleComponent_mem
    (Z : Set X) (D : IrreducibleComponent (otherComponentsSubscheme Z)) :
    (otherComponentsι Z) '' D.val ∈ irreducibleComponents X \ {Z} := by
  let j := otherComponentsι Z
  let S := irreducibleComponents X \ {Z}
  have hR : Set.range j = ⋃₀ S := by
    rw [range_otherComponentsι]
    ext x
    simp [S, otherComponentSet, and_assoc]
  have hS : S.Finite := NoetherianSpace.finite_irreducibleComponents.sdiff
  have hD : IsIrreducible (j '' D.val) := D.property.1.image _ j.continuous.continuousOn
  have hSub : j '' D.val ⊆ ⋃₀ S := hR ▸ Set.image_subset_range _ _
  obtain ⟨W, hw, hsub⟩ := isIrreducible_iff_sUnion_isClosed.mp hD hS.toFinset
    (fun W hw => isClosed_of_mem_irreducibleComponents W (hS.mem_toFinset.mp hw).1)
    (hS.coe_toFinset.symm ▸ hSub)
  have hW : W ∈ S := hS.mem_toFinset.mp hw
  have hWj : W ⊆ Set.range j := hR.symm ▸ Set.subset_sUnion_of_mem hW
  let e := j.isClosedEmbedding.isEmbedding.homeomorphOfSubsetRange hWj
  have hI : IsIrreducible (j ⁻¹' W) :=
    isIrreducible_iff_irreducibleSpace.mpr
      (e.irreducibleSpace_iff.mpr (isIrreducible_iff_irreducibleSpace.mp hW.1.1))
  have hDj : D.val ⊆ j ⁻¹' W := Set.image_subset_iff.mp hsub
  have hEq : D.val = j ⁻¹' W := hDj.antisymm (D.property.2 hI hDj)
  rw [hEq, Set.image_preimage_eq_of_subset hWj]
  exact hW

/-- Removing one component from the original reduced closed union
strictly decreases the number of irreducible components. -/
theorem actualOtherComponents_irreducibleComponent_card_lt
    (Z : IrreducibleComponent X) :
    Nat.card (IrreducibleComponent (otherComponentsSubscheme Z.val)) <
      Nat.card (IrreducibleComponent X) := by
  classical
  let j := otherComponentsι Z.val
  let : NoetherianSpace ↥(otherComponentsSubscheme Z.val) :=
    j.isClosedEmbedding.isEmbedding.isInducing.noetherianSpace
  let : Finite (IrreducibleComponent (otherComponentsSubscheme Z.val)) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  let : Finite (IrreducibleComponent X) := NoetherianSpace.finite_irreducibleComponents.to_subtype
  let := Fintype.ofFinite (IrreducibleComponent (otherComponentsSubscheme Z.val))
  let := Fintype.ofFinite (IrreducibleComponent X)
  let f (D : IrreducibleComponent (otherComponentsSubscheme Z.val)) : IrreducibleComponent X :=
    ⟨j '' D.val, (actualOtherComponents_image_irreducibleComponent_mem Z.val D).1⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_injective_of_notMem f ?_ (b := Z) ?_
  · intro D E h
    apply Subtype.ext
    exact (Set.image_injective.mpr j.isClosedEmbedding.injective) (congrArg Subtype.val h)
  · rintro ⟨D, hD⟩
    exact (actualOtherComponents_image_irreducibleComponent_mem Z.val D).2
      (Set.mem_singleton_iff.mpr (congrArg Subtype.val hD))

end WP.AlgebraicGeometry.MarkedCurves
