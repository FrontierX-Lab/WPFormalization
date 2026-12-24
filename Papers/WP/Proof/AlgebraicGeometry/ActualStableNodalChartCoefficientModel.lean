import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeNodalRingCoefficientModel
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeNodeChartCover
import Papers.WP.Proof.AlgebraicGeometry.MarkedStableFamilies

/-! The finite coefficient tower is carried by genuine affine
neighbourhoods of the original stable marked curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.UniversalSmoothing WP.Geometry.Prestable
open NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves

variable (K R : Type) [Field K] [CommRing R] [Algebra K R] [DecidableEq R]
  {X Z : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of R)} {j : Z ⟶ X}

/-- An actual affine chart in the given nodal neighbourhood and its
finite coefficient tower on the original relative node coordinates. -/
structure ActualFiniteCoefficientNodalAffineNeighbourhood
    (c : ActualRelativeStandardNodeChart p j) (z : Z) where
  ring : CommRingCat.{0}
  toNeighbourhood : Spec ring ⟶ Z
  open_toNeighbourhood : IsOpenImmersion toNeighbourhood
  point : Spec ring
  point_eq : toNeighbourhood point = z
  projection_eq :
    let _ : CommRing c.coeff := c.coeffRing
    (toNeighbourhood ≫ j) ≫ p =
      (toNeighbourhood ≫ c.n) ≫ relativeAffineNodeProjection c.smoothing ≫ c.v
  coefficientModel :
    let _ : CommRing c.coeff := c.coeffRing
    let _ : Algebra R c.coeff := (Spec.preimage c.v).hom.toAlgebra
    let _ : Algebra (NodeTensor.CoordinateRing c.coeff c.smoothing) ring :=
      (Spec.preimage (toNeighbourhood ≫ c.n)).hom.toAlgebra
    ActualEtaleRelativeNodalAffineRingModel K R c.coeff c.smoothing ring

set_option maxHeartbeats 1300000 in
-- The ring maps are the actual inverse Spec comparisons of the two étale projections.
/-- Refine any point of the actual nodal chart to an affine open and
construct its literal finite coefficient tower. -/
theorem exists_actualFiniteCoefficientNodalAffineNeighbourhood
    (c : ActualRelativeStandardNodeChart p j) (z : Z) :
    Nonempty (ActualFiniteCoefficientNodalAffineNeighbourhood K R c z) := by
  let _ : CommRing c.coeff := c.coeffRing
  let _ : Algebra R c.coeff := (Spec.preimage c.v).hom.toAlgebra
  have hv : Etale (Spec.map (Spec.preimage c.v)) := by
    rw [Spec.map_preimage]
    exact c.vEtale
  let _ : Algebra.Etale R c.coeff :=
    RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp hv)
  obtain ⟨E, i, hi, x, hx⟩ := Scheme.exists_Spec_apply_eq z
  let _ : IsOpenImmersion i := hi
  let _ : Etale c.n := c.nEtale
  let _ : Algebra (NodeTensor.CoordinateRing c.coeff c.smoothing) E :=
    (Spec.preimage (i ≫ c.n)).hom.toAlgebra
  have hn : Etale (Spec.map (Spec.preimage (i ≫ c.n))) := by
    rw [Spec.map_preimage]
    infer_instance
  let _ : Algebra.Etale (NodeTensor.CoordinateRing c.coeff c.smoothing) E :=
    RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp hn)
  obtain ⟨M⟩ := exists_actualEtaleRelativeNodalAffineRingModel K R c.coeff c.smoothing E
  exact ⟨{
    ring := E
    toNeighbourhood := i
    open_toNeighbourhood := hi
    point := x
    point_eq := hx
    projection_eq := by simp only [Category.assoc, c.projection_eq]
    coefficientModel := M }⟩

set_option maxHeartbeats 900000 in
-- The original family supplies relative charts over every geometric field fibre.
/-- Each point on the original stable marked curve has either an actual
smooth relative-curve neighbourhood or an actual étale nodal
neighbourhood whose affine tower has a finite coefficient model. -/
theorem actualStableMarkedCurvePoint_finiteCoefficientNodalChart
    {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (x : F.prestable.curve) :
    (∃ (Z : Scheme.{0}) (j : Z ⟶ F.prestable.curve) (z : Z),
      j z = x ∧ IsOpenImmersion j ∧
        SmoothOfRelativeDimension 1 (j ≫ F.prestable.projection)) ∨
    (∃ (Z : Scheme.{0}) (j : Z ⟶ F.prestable.curve) (z : Z),
      j z = x ∧ Etale j ∧
      ∃ c : ActualRelativeStandardNodeChart F.prestable.projection j,
        Nonempty (ActualFiniteCoefficientNodalAffineNeighbourhood K R c z)) := by
  let _ : IsProper F.prestable.projection := F.prestable.proper
  let _ : Flat F.prestable.projection := F.prestable.flat
  let _ : LocallyOfFinitePresentation F.prestable.projection := F.prestable.lfp
  obtain ⟨Z, j, z, hx, hEt, hChart⟩ :=
    actualRelativeStandardNodeChart_cover_openRelativeOne_arbitraryBase F.prestable.projection
      (fun L _ b ↦ (F.prestable.geometricFibres L b).nodal) x
  rcases hChart with ⟨hOpen, hDim⟩ | hNode
  · exact Or.inl ⟨Z, j, z, hx, hOpen, hDim⟩
  · obtain ⟨c⟩ := hNode
    exact Or.inr ⟨Z, j, z, hx, hEt, c,
      exists_actualFiniteCoefficientNodalAffineNeighbourhood K R c z⟩

end WP.AlgebraicGeometry.MarkedCurves
