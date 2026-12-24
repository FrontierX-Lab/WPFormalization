import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralFiniteTypeSchemeNormalization
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! A finite morphism cannot identify strictly comparable points.
The actual finite normalization of an integral curve is still a curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology

namespace WP.AlgebraicGeometry.MarkedCurves

set_option maxHeartbeats 700000 in
-- Both points in the same actual fibre inherit its discrete topology.
/-- A locally quasi-finite morphism cannot increase the Krull dimension. -/
theorem actualLocallyQuasiFiniteMorphism_dimension_le {X Y : Scheme.{0}}
    (f : X ⟶ Y) [LocallyQuasiFinite f] : topologicalKrullDim X ≤ topologicalKrullDim Y := by
  let _ : PartialOrder ↥X := specializationOrder ↥X
  let _ : PartialOrder ↥Y := specializationOrder ↥Y
  rw [topologicalKrullDim, topologicalKrullDim,
    Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X)),
    Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))]
  apply Order.krullDim_le_of_strictMono f
  intro a b hab
  have hs : b ⤳ a := hab.le
  have ht : f b ⤳ f a := hs.map f.continuous
  refine lt_of_le_of_ne ht fun h ↦ hab.ne ?_
  let P : Set X := f ⁻¹' {f a}
  let a' : P := ⟨a, rfl⟩
  let b' : P := ⟨b, h.symm⟩
  let _ : DiscreteTopology P :=
    isDiscrete_iff_discreteTopology.mp (f.isDiscrete_preimage_singleton (f a))
  have hsp : b' ⤳ a' := IsInducing.subtypeVal.specializes_iff.mp hs
  exact congrArg Subtype.val (specializes_iff_eq.mp hsp).symm

set_option maxHeartbeats 1100000 in
-- The surjective original normalization contains two distinct points above original points.
/-- The genuine finite normalization of an original integral curve has
Krull dimension one. -/
theorem actualIntegralCurveNormalization_dimension_eq_one
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType p] (hDim : topologicalKrullDim X = 1) :
    topologicalKrullDim (actualIntegralSchemeNormalization X) = 1 := by
  let N := actualIntegralSchemeNormalization X
  let ν := actualIntegralSchemeNormalizationMap X
  let _ : IsFinite ν := actualIntegralSchemeNormalizationMap_finite p
  refine le_antisymm ((actualLocallyQuasiFiniteMorphism_dimension_le ν).trans hDim.le) ?_
  let _ : PartialOrder ↥X := specializationOrder ↥X
  let _ : PartialOrder ↥N := specializationOrder ↥N
  have hX : 1 ≤ Order.krullDim (↥X) := by
    rw [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))]
    exact hDim.ge
  obtain ⟨a, b, hab⟩ := Order.one_le_krullDim_iff.mp hX
  let _ : Surjective ν := actualIntegralSchemeNormalizationMap_surjective p
  obtain ⟨u, hu⟩ := ν.surjective a
  obtain ⟨v, hv⟩ := ν.surjective b
  have huv : u ≠ v := fun h ↦ hab.ne (hu.symm.trans ((congrArg ν h).trans hv))
  change 1 ≤ topologicalKrullDim N
  rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := N)),
    Order.one_le_krullDim_iff]
  let w := genericPoint N
  have hSp (x : N) : w ⤳ x := (genericPoint_spec N).specializes (Set.mem_univ x)
  by_cases h : u = w
  · exact ⟨v, w, lt_of_le_of_ne (hSp v) (fun he ↦ huv (h.trans he.symm))⟩
  · exact ⟨u, w, lt_of_le_of_ne (hSp u) h⟩

end WP.AlgebraicGeometry.MarkedCurves
