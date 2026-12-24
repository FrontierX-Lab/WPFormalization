import Papers.WP.Proof.AlgebraicGeometry.ActualBranchNodeProjection

/-! Dominance of the quadratic projection and normalization finiteness on the node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open WP.AlgebraicGeometry.UniversalSmoothing WP.Geometry.NodeAlgebra
open NodeLaurent Polynomial

variable {R : Type} [CommRing R] (d : R)

theorem node_transcendental : Transcendental R (nodeX d) := by
  intro h
  have h' := h.algHom (coordinateMap R d false)
  have ht : Transcendental R (LaurentPolynomial.T 1 : LaurentPolynomial R) := by
    rw [transcendental_iff_injective]
    have he : aeval (R := R) (LaurentPolynomial.T 1 : LaurentPolynomial R) = toLaurentAlg :=
      Polynomial.algHom_ext (by rw [aeval_X]; exact toLaurent_X.symm)
    rw [he]
    exact Polynomial.toLaurent_injective
  rw [nodeX, coordinateMap_mk, planeMap_inner] at h'
  exact ht h'

variable [IsDomain R]

theorem node_projection_injective (hd : d ≠ 0) :
    Function.Injective (aeval (R := R) (nodeX d + nodeY d)) := by
  rw [← transcendental_iff_injective]
  intro h
  let : IsDomain (NodeRing R d) := node_domain d hd
  let S := Algebra.adjoin R ({nodeX d + nodeY d} : Set (NodeRing R d))
  let : Algebra.IsAlgebraic R S := S.isAlgebraic_iff.mp
    (Algebra.isAlgebraic_adjoin_singleton_iff.mpr h)
  let : Module.Finite S (NodeRing R d) :=
    node_finite d S ⟨_, Algebra.subset_adjoin (Set.mem_singleton _)⟩ rfl
  let : Algebra.IsAlgebraic S (NodeRing R d) := Algebra.IsAlgebraic.of_finite _ _
  let : Algebra.IsAlgebraic R (NodeRing R d) := Algebra.IsAlgebraic.trans R S _
  exact node_transcendental d (Algebra.IsAlgebraic.isAlgebraic _)

theorem node_normalization (hd : d ≠ 0) (h : FiniteNormalization R[X]) :
    FiniteNormalization (NodeRing R d) := by
  let : IsDomain (NodeRing R d) := node_domain d hd
  let f := aeval (R := R) (nodeX d + nodeY d)
  let : Algebra R[X] (NodeRing R d) := f.toRingHom.toAlgebra
  let : Module R[X] (NodeRing R d) := f.toRingHom.toAlgebra.toModule
  let : SMul R[X] (NodeRing R d) := f.toRingHom.toAlgebra.toSMul
  let : IsScalarTower R R[X] (NodeRing R d) :=
    IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  let : Module.Finite R[X] (NodeRing R d) := node_finite d R[X] X (aeval_X _)
  exact h.finite (node_projection_injective d hd)

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
