import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleGroundCoefficientModels
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalChartCoefficientModels
import Mathlib.RingTheory.Smooth.Flat

/-! The entire affine étale-base, nodal-equation and étale-chart tower
has one finite coefficient model with the original scalar comparisons. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

open ActualFiniteCoefficientTensor
open WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor

variable (K R B : Type) [Field K] [CommRing R] [CommRing B] [Algebra K R] [Algebra R B]
  [DecidableEq R]

/-- The actual map from a finite coefficient tensor stage to the
original étale ground ring. -/
def actualRelativeNodalGroundCoefficientMap (w : Finset R) (B₀ : Type)
    [CommRing B₀] [Algebra (base K R w) B₀]
    (e : R ⊗[base K R w] B₀ ≃ₐ[R] B) (s : Finset R) :
    next K R w s ⊗[base K R w] B₀ →ₐ[ℤ] B :=
  e.toRingEquiv.toIntAlgEquiv.toAlgHom.comp (coefficientMap K R w B₀ s).toRingHom.toIntAlgHom

/-- The literal finite coefficient tensor stage viewed inside the original
étale ground algebra. -/
def actualRelativeNodalGroundCoefficientStage (w : Finset R) (B₀ : Type)
    [CommRing B₀] [Algebra (base K R w) B₀]
    (e : R ⊗[base K R w] B₀ ≃ₐ[R] B) (s : Finset R) : Subalgebra ℤ B :=
  (actualRelativeNodalGroundCoefficientMap K R B w B₀ e s).range

/-- The literal original node coordinates with coefficients at the chosen
stage of the original étale ground algebra. -/
def actualRelativeNodalNodeCoefficientStage (w : Finset R) (B₀ : Type)
    [CommRing B₀] [Algebra (base K R w) B₀]
    (e : R ⊗[base K R w] B₀ ≃ₐ[R] B) (a : B)
    (s : {s : Finset R // a ∈ actualRelativeNodalGroundCoefficientStage K R B w B₀ e s}) :
    Subalgebra ℤ (CoordinateRing B a) :=
  (actualNodalChartCoefficientMap (actualRelativeNodalGroundCoefficientStage K R B w B₀ e)
    a s).range

set_option maxHeartbeats 1000000 in
-- The ground and chart algebra instances carry different dependent scalar bases.
/-- A finite coefficient model for the complete actual affine nodal chart.
The outer chart pulls back over the literal original node quotient. -/
structure ActualEtaleRelativeNodalAffineRingModel (a : B) (E : Type)
    [CommRing E] [Algebra (CoordinateRing B a) E] where
  start : Finset R
  ground : Type
  [groundRing : CommRing ground]
  [groundAlgebra : Algebra (base K R start) ground]
  groundEtale : Algebra.Etale (base K R start) ground
  groundIso : R ⊗[base K R start] ground ≃ₐ[R] B
  stage : {s : Finset R // a ∈
    actualRelativeNodalGroundCoefficientStage K R B start ground groundIso s}
  chart : Type
  [chartRing : CommRing chart]
  [chartAlgebra : Algebra
    (actualRelativeNodalNodeCoefficientStage K R B start ground groundIso a stage) chart]
  chartEtale : Algebra.Etale
    (actualRelativeNodalNodeCoefficientStage K R B start ground groundIso a stage) chart
  chartIso : CoordinateRing B a ⊗[actualRelativeNodalNodeCoefficientStage
      K R B start ground groundIso a stage] chart ≃ₐ[CoordinateRing B a] E

namespace ActualEtaleRelativeNodalAffineRingModel

variable {K R B} {a : B} {E : Type} [CommRing E] [Algebra (CoordinateRing B a) E]
  (M : ActualEtaleRelativeNodalAffineRingModel K R B a E)

/-- The chosen coefficient subalgebra of the original ground ring is
the actual tensor extension along the indicated finite coefficient inclusion. -/
def groundRangeIso :
    let _ : CommRing M.ground := M.groundRing
    let _ : Algebra (base K R M.start) M.ground := M.groundAlgebra
    next K R M.start M.stage.1 ⊗[base K R M.start] M.ground ≃ₐ[ℤ]
      (actualRelativeNodalGroundCoefficientMap K R B
        M.start M.ground M.groundIso M.stage.1).range :=
  let _ : CommRing M.ground := M.groundRing
  let _ : Algebra (base K R M.start) M.ground := M.groundAlgebra
  let _ : Algebra.Etale (base K R M.start) M.ground := M.groundEtale
  AlgEquiv.ofInjective _ (M.groundIso.injective.comp
    (coefficientMap_injective K R M.start M.ground M.stage.1))

end ActualEtaleRelativeNodalAffineRingModel

set_option maxHeartbeats 1100000 in
-- The construction checks both tensor extensions and their induced node models.
/-- The actual étale ground, the nodal equation, and the actual étale
affine chart descend together over one finite coefficient enlargement. -/
theorem exists_actualEtaleRelativeNodalAffineRingModel [Algebra.Etale R B]
    (a : B) (E : Type) [CommRing E] [Algebra (CoordinateRing B a) E]
    [Algebra.Etale (CoordinateRing B a) E] :
    Nonempty (ActualEtaleRelativeNodalAffineRingModel K R B a E) := by
  obtain ⟨D, B₀, _, _, hD, hEt, ⟨e⟩⟩ := Algebra.Etale.exists_subalgebra_fg K R B
  obtain ⟨w, rfl⟩ := hD
  let C := actualRelativeNodalGroundCoefficientStage K R B w B₀ e.symm
  have hCover (s : Finset B) : ∃ t : Finset R, ∀ x ∈ s, x ∈ C t := by
    classical
    obtain ⟨t, ht⟩ := coefficientMap_covers K R w B₀ (s.image e)
    refine ⟨t, fun x hx ↦ ?_⟩
    obtain ⟨y, hy⟩ := ht (e x) (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    exact ⟨y, (congrArg e.symm hy).trans (e.symm_apply_apply x)⟩
  obtain ⟨s, E₀, hRing, hAlgebra, hChart, ⟨q⟩⟩ :=
    exists_actualEtaleNodalChart_over_coveringSubalgebras C a hCover (E := E)
  exact ⟨{
    start := w
    ground := B₀
    groundEtale := hEt
    groundIso := e.symm
    stage := s
    chart := E₀
    chartRing := hRing
    chartAlgebra := hAlgebra
    chartEtale := hChart
    chartIso := q }⟩

end WP.AlgebraicGeometry.MarkedCurves
