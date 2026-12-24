import Papers.WP.Proof.AlgebraicGeometry.ActualNodalComponentDimension
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalComponentAmbientPolePoint

/-! The non-smooth points of the original nodal field curve form a finite
closed subset. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}}

/-- A point outside a given original open containing every component generic
point is closed on the original nodal curve. -/
theorem actualNodalCurve_pointOutsideGenericOpen_closed
    (q : X ⟶ Spec (CommRingCat.of K)) (hNodal : AtWorstNodal q) (G : X.Opens)
    (hGeneric : ∀ Z (hZ : Z ∈ irreducibleComponents X), hZ.1.genericPoint ∈ G)
    (x : X) (hx : x ∉ G) : IsClosed ({x} : Set X) := by
  let : PartialOrder ↥X := specializationOrder ↥X
  have hd : Order.krullDim ↥X ≤ 1 :=
    (sober_dimension_eq_order (X := ↥X)).symm ▸ actualNodalCurve_dimensionLeOne q hNodal
  let Z := irreducibleComponent x
  have hZ : Z ∈ irreducibleComponents X := irreducibleComponent_mem_irreducibleComponents x
  let y := hZ.1.genericPoint
  have hy : IsGenericPoint y Z :=
    hZ.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents Z hZ)
  have hyG : y ∈ G := hGeneric Z hZ
  have hxy : x ≤ y := hy.specializes mem_irreducibleComponent
  have hnMax : ¬ IsMax x := fun h => hx (le_antisymm hxy (h hxy) ▸ hyG)
  have hMin : IsMin x := ((Order.krullDim_le_one_iff.mp hd) x).resolve_right hnMax
  apply closure_eq_iff_isClosed.mp
  refine Set.Subset.antisymm (fun w hw => ?_) subset_closure
  have hwx : w ≤ x := specializes_iff_mem_closure.mpr hw
  exact Set.mem_singleton_iff.mpr (le_antisymm hwx (hMin hwx))

/-- The complement of a given original open containing every component
of a noetherian nodal curve's generic point is finite. -/
theorem actualNodalCurve_outsideGenericOpen_finite [NoetherianSpace X]
    (q : X ⟶ Spec (CommRingCat.of K)) (hNodal : AtWorstNodal q) (G : X.Opens)
    (hGeneric : ∀ Z (hZ : Z ∈ irreducibleComponents X), hZ.1.genericPoint ∈ G) :
    ((G : Set X)ᶜ).Finite := by
  let S := (G : Set X)ᶜ
  obtain ⟨D, hD, hClosed, hIrred, hUnion⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible G.2.isClosed_compl
  change S = ⋃₀ D at hUnion
  change S.Finite
  rw [hUnion]
  apply hD.sUnion
  intro Z hZ
  let I := hIrred Z hZ
  let x := I.genericPoint
  have hx : IsGenericPoint x Z := I.isGenericPoint_genericPoint (hClosed Z hZ)
  have hxS : x ∈ S := hUnion.symm ▸ Set.mem_sUnion_of_mem hx.mem hZ
  have hxClosed : IsClosed ({x} : Set X) :=
    actualNodalCurve_pointOutsideGenericOpen_closed q hNodal G hGeneric x hxS
  rw [← hx.def, closure_eq_iff_isClosed.mpr hxClosed]
  exact Set.finite_singleton x

/-- Each original non-smooth point of a nodal field curve is closed. -/
theorem actualNodalCurve_nonSmooth_point_closed
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFinitePresentation q]
    (hNodal : AtWorstNodal q) (x : X) (hx : x ∉ q.smoothLocus) :
    IsClosed ({x} : Set X) := by
  apply actualNodalCurve_pointOutsideGenericOpen_closed q hNodal q.smoothLocus _ x hx
  intro Z hZ
  exact actualNodal_componentGenericPoint_mem_smoothLocus q hNodal hZ
    (hZ.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents Z hZ))

/-- The literal closed complement of the original smooth locus is finite. -/
theorem actualNodalCurve_nonSmooth_finite [NoetherianSpace X]
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFinitePresentation q]
    (hNodal : AtWorstNodal q) : ((q.smoothLocus : Set X)ᶜ).Finite := by
  apply actualNodalCurve_outsideGenericOpen_finite q hNodal q.smoothLocus
  intro Z hZ
  exact actualNodal_componentGenericPoint_mem_smoothLocus q hNodal hZ
    (hZ.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents Z hZ))

end WP.AlgebraicGeometry.MarkedCurves
