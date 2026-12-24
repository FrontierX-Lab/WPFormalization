import Papers.WP.Proof.AlgebraicGeometry.ActualClosedRestOfCurveComponent
import Papers.WP.Proof.AlgebraicGeometry.SoberSchemeDimensionCovers
import Mathlib.AlgebraicGeometry.Artinian
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! The genuine schematic intersection of an original reduced curve
component and the remaining closed part is finite over the original field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.ComponentStability
open Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves

attribute [local instance] specializationOrder

/-- A proper original zero-dimensional scheme over a field is finite,
including when the original coefficient scheme is nonreduced. -/
theorem actualProperZeroDimensional_isFinite {K : Type} [Field K] {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q] (hDim : topologicalKrullDim X ≤ 0) :
    IsFinite q := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  let : IsLocallyArtinian X := IsLocallyArtinian.of_topologicalKrullDim_le_zero hDim
  let : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace q
  let : Finite ↥X := finite_of_compact_of_discrete
  let : LocallyQuasiFinite q := LocallyQuasiFinite.of_finite_preimage_singleton q
    (fun _ => Set.toFinite _)
  exact IsFinite.of_isProper_of_locallyQuasiFinite q

private theorem actualProperClosedInIntegralCurve_dimensionZero {X Y : Scheme.{0}}
    [IsIntegral X] (f : Y ⟶ X) [IsClosedImmersion f]
    (hDim : topologicalKrullDim X ≤ 1) (hProper : Set.range f ≠ Set.univ) :
    topologicalKrullDim Y ≤ 0 := by
  rw [sober_dimension_eq_order, Order.krullDim_nonpos_iff_forall_isMax]
  intro x y hxy
  by_contra! hne
  have h₁ : f x < f y := lt_of_le_of_ne (hxy.map f.continuous)
    (fun e => hne (f.isClosedEmbedding.injective e).symm.le)
  have hN : genericPoint ↥X ∉ Set.range f := by
    intro hg
    apply hProper
    exact Set.eq_univ_of_univ_subset (by
      rw [← genericPoint_closure ↥X]
      exact closure_minimal (Set.singleton_subset_iff.mpr hg) f.isClosedEmbedding.isClosed_range)
  have h₂ : f y < genericPoint ↥X := lt_of_le_of_ne (genericPoint_specializes (f y)) (by
    intro e
    exact hN ⟨y, e⟩)
  have h : Order.krullDim X ≤ 1 := (sober_dimension_eq_order (X := ↥X)) ▸ hDim
  rcases Order.krullDim_le_one_iff.mp h (f y) with hm | hM
  · exact h₁.not_ge (hm h₁.le)
  · exact h₂.not_ge (hM h₂.le)

set_option maxHeartbeats 950000 in
-- The two original closed immersions determine the strict support of the actual intersection.
/-- The original schematic attachment of a reduced component in a proper
reduced curve to the actual remaining components is finite over its field. -/
theorem actualProperCurve_componentAttachment_isFinite {K : Type} [Field K] {X : Scheme.{0}}
    [IsNoetherian X] (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
    (hDim : topologicalKrullDim X ≤ 1) (I : X.IdealSheafData) [IsIntegral I.subscheme]
    (hI : Set.range I.subschemeι ∈ irreducibleComponents X) :
    IsFinite
      ((I ⊔ vanishingIdeal (otherComponentsClosed (Set.range I.subschemeι))).subschemeι ≫ q) := by
  let Z := Set.range I.subschemeι
  let J := vanishingIdeal (otherComponentsClosed Z)
  let L := I ⊔ J
  let k : L.subscheme ⟶ I.subscheme := inclusion (le_sup_left : I ≤ L)
  let : IsClosedImmersion k := inferInstanceAs (IsClosedImmersion (inclusion _))
  have hComp : k ≫ I.subschemeι = L.subschemeι := inclusion_subschemeι _
  have hNo : Set.range k ≠ Set.univ := by
    intro he
    have hSub : Z ⊆ ⋃₀ (irreducibleComponents X \ {Z}) := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨y, hy⟩ : x ∈ Set.range k := he.symm ▸ Set.mem_univ x
      have hRange : I.subschemeι x ∈ Set.range J.subschemeι := by
        let j : L.subscheme ⟶ J.subscheme := inclusion (le_sup_right : J ≤ L)
        refine ⟨j y, ?_⟩
        rw [← Scheme.Hom.comp_apply, inclusion_subschemeι, ← hComp, Scheme.Hom.comp_apply, hy]
      change I.subschemeι x ∈ Set.range (otherComponentsι Z) at hRange
      rw [range_otherComponentsι] at hRange
      obtain ⟨W, hW, hWZ, hWx⟩ := hRange
      exact Set.mem_sUnion_of_mem hWx ⟨hW, hWZ⟩
    have hZ := mem_of_subset_sUnion_irreducibleComponents Z hI _
      NoetherianSpace.finite_irreducibleComponents.sdiff Set.sdiff_subset hSub
    exact hZ.2 (Set.mem_singleton Z)
  have hDimI : topologicalKrullDim I.subscheme ≤ 1 :=
    I.subschemeι.isClosedEmbedding.isInducing.topologicalKrullDim_le.trans hDim
  exact actualProperZeroDimensional_isFinite (L.subschemeι ≫ q)
    (actualProperClosedInIntegralCurve_dimensionZero k hDimI hNo)

end WP.AlgebraicGeometry.MarkedCurves
