import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeExceptionalFibre
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeContractionPuncturedIso
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeMarkedIdeal
import Papers.WP.Proof.AlgebraicGeometry.TwoOpenPushoutOverlap
import Papers.WP.Proof.Geometry.Node.NodeCoordinateReduced

/-! The actual zero expansion is reduced and covered by its exceptional line and the original punctured curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry WP.Geometry.NodeAlgebra WP.Geometry.ProjectiveNodeComponents

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable (K : Type) [Field K]

private abbrev A := OriginalRing (0 : K) 0

local instance puncturedOriginalZeroRing : CommRing (A K) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing K ((0 : K) * 0)))

private def zeroAffineNodeEquiv : NodeTensor.CoordinateRing K (0 : K) ≃ₐ[K] NodeAlgebra.CoordinateRing K :=
  Ideal.quotientEquivAlgOfEq K (by simp [NodeTensor.equationIdeal, NodeTensor.equation, NodeAlgebra.nodeIdeal])

/-- The actual expanded scheme over a zero-parameter node is reduced. -/
theorem expandedZero_reduced : AlgebraicGeometry.IsReduced (expandedCurve (0 : K) 0) := by
  have : _root_.IsReduced (NodeAlgebra.CoordinateRing K) := NodeReduced.coordinateRing_reduced K
  have : _root_.IsReduced (NodeTensor.CoordinateRing K (0 : K)) :=
    isReduced_of_injective (zeroAffineNodeEquiv K).toRingHom (zeroAffineNodeEquiv K).injective
  let cover := pushoutTwoChartCover
    (overlapToNodalChart (0 : K) false) (overlapToNodalChart (0 : K) true)
  let : ∀ b, AlgebraicGeometry.IsReduced (cover.X b) := by
    intro b
    change Bool at b
    cases b <;>
      exact (inferInstance : AlgebraicGeometry.IsReduced
        (Spec (CommRingCat.of (NodeTensor.CoordinateRing K (0 : K)))))
  exact AlgebraicGeometry.IsReduced.of_openCover _ cover

private theorem zeroMark_x :
    firstMarkEquation (0 : K) 0 = branchCoordinate ((0 : K) * 0) false := by
  unfold firstMarkEquation
  change Ideal.Quotient.mk (NodeTensor.equationIdeal K ((0 : K) * 0)) (innerX K) -
    algebraMap K (A K) 0 = _
  rw [map_zero, sub_zero]
  rfl

private theorem zeroMark_y :
    secondMarkEquation (0 : K) 0 = branchCoordinate ((0 : K) * 0) true := by
  unfold secondMarkEquation
  change Ideal.Quotient.mk (NodeTensor.equationIdeal K ((0 : K) * 0)) (outerY K) -
    algebraMap K (A K) 0 = _
  rw [map_zero, sub_zero]
  rfl

private theorem zeroNodePoint_apply (t : Spec (CommRingCat.of K)) :
    (originalZeroNodePoint K t).asIdeal = RingHom.ker (originalMark (0 : K) 0).toRingHom := by
  change t.asIdeal.comap (originalMark (0 : K) 0).toRingHom =
    RingHom.ker (originalMark (0 : K) 0).toRingHom
  have h : t.asIdeal = ⊥ := Ideal.eq_bot_of_prime _
  rw [h, RingHom.ker]

private theorem zeroNode_punctured_or_origin (x : Spec (CommRingCat.of (A K))) :
    x ∈ originalNodePuncturedOpen (0 : K) 0 ∨ x ∈ Set.range (originalZeroNodePoint K) := by
  by_cases hx : x ∈ originalNodePuncturedOpen (0 : K) 0
  · exact Or.inl hx
  right
  let t : PrimeSpectrum K := ⟨⊥, inferInstance⟩
  have hₘ : (RingHom.ker (originalMark (0 : K) 0).toRingHom).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun a =>
      ⟨algebraMap K (A K) a, (originalMark (0 : K) 0).commutes a⟩
  have hle : RingHom.ker (originalMark (0 : K) 0).toRingHom ≤ x.asIdeal := by
    rw [markIdeal_eq, zeroMark_x, zeroMark_y, Ideal.span_le]
    have h := not_or.mp (mt (mem_originalNodePuncturedOpen_iff (0 : K) 0 x).mpr hx)
    rintro a (ha | ha)
    · rw [ha]
      exact not_not.mp h.1
    · rw [ha]
      exact not_not.mp h.2
  refine ⟨t, PrimeSpectrum.ext ?_⟩
  rw [zeroNodePoint_apply]
  exact hₘ.eq_of_le x.isPrime.ne_top hle

/-- Every point of the actual expansion either belongs to the unchanged punctured
curve or comes from its actual exceptional projective-line fibre. -/
theorem expandedZero_mem_punctured_or_exceptional (z : expandedCurve (0 : K) 0) :
    z ∈ contraction (0 : K) 0 ⁻¹ᵁ originalNodePuncturedOpen (0 : K) 0 ∨
      z ∈ Set.range (exceptionalInclusion K) := by
  rcases zeroNode_punctured_or_origin K (contraction (0 : K) 0 z) with h | ⟨t, ht⟩
  · exact Or.inl h
  · right
    obtain ⟨p, hp, _⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := contraction (0 : K) 0) (g := originalZeroNodePoint K) z t ht.symm
    let H := exceptionalFibre_isPullback K
    refine ⟨H.isoPullback.inv p, ?_⟩
    change (H.isoPullback.inv ≫ exceptionalInclusion K) p = z
    rw [H.isoPullback_inv_fst]
    exact hp

/-- These two genuine pieces jointly cover the underlying reduced expansion. -/
theorem expandedZero_exceptionalAndPunctured_surjective :
    Surjective (coprod.desc
      (contraction (0 : K) 0 ⁻¹ᵁ originalNodePuncturedOpen (0 : K) 0).ι (exceptionalInclusion K)) := by
  let U := contraction (0 : K) 0 ⁻¹ᵁ originalNodePuncturedOpen (0 : K) 0
  let W := projectiveLine K
  let l : U.toScheme ⟶ U.toScheme ⨿ W := coprod.inl
  let r : W ⟶ U.toScheme ⨿ W := coprod.inr
  let d := coprod.desc U.ι (exceptionalInclusion K)
  constructor
  intro z
  rcases expandedZero_mem_punctured_or_exceptional K z with h | ⟨p, hp⟩
  · refine ⟨l ⟨z, h⟩, ?_⟩
    change (l ≫ d) ⟨z, h⟩ = z
    dsimp only [l, d]
    rw [coprod.inl_desc]
    rfl
  · refine ⟨r p, ?_⟩
    change (r ≫ d) p = z
    dsimp only [r, d]
    rw [coprod.inr_desc]
    exact hp

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
