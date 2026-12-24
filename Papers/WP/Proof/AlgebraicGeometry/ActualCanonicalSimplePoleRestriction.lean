import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalSimplePole
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalSectionLineCover
import Papers.WP.Proof.AlgebraicGeometry.ActualClosedMarkGlobalLift

/-! Shrink a normalized pole and the dual line to the same neighbourhood
of the original image of a section, without changing the principal part. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem res_res {X : Scheme.{0}} {U V W : X.Opens} (k : W ≤ V) (h : V ≤ U)
    (z : Γ(X, U)) : openCoefficientRestriction k (openCoefficientRestriction h z) =
      openCoefficientRestriction (k.trans h) z := by
  rw [← RingHom.comp_apply, ← openCoefficientRestriction_trans]

variable {R : Type} [CommRing R] [IsLocalRing R] {X Y : Scheme.{0}}
  {σ : Spec (CommRingCat.of R) ⟶ X} [IsClosedImmersion σ]

set_option maxHeartbeats 1000000 in
-- Restrict the regular Cartier equation and the pole identity in four coefficient rings.
/-- A normalized simple pole over a local base restricts to any smaller open
containing the special point of the mark. -/
theorem ActualMarkSimplePole.restrict_exists {W W' : X.Opens} (s : ActualMarkSimplePole σ W)
    (hW : W' ≤ W) (hx : σ (IsLocalRing.closedPoint R) ∈ W') :
    Nonempty (ActualMarkSimplePole σ W') := by
  obtain ⟨U, hU, hPt, hUV⟩ := exists_isAffineOpen_mem_and_subset
    (show σ (IsLocalRing.closedPoint R) ∈ s.U.val ⊓ W' from
      ⟨s.covers (Set.mem_range_self _), hx⟩)
  let h : U ≤ s.U.val := fun _ hz ↦ (hUV hz).1
  let k : U ≤ W' := fun _ hz ↦ (hUV hz).2
  let φ := X.presheaf.map (homOfLE h).op
  let _ := φ.hom.toAlgebra
  let _ : IsOpenImmersion (Spec.map φ) :=
    affineOpenCoefficientRestriction_isOpenImmersion (U := s.U.val) (V := U)
      s.U.property hU h
  let _ : Module.Flat Γ(X, s.U.val) Γ(X, U) :=
    (HasRingHomProperty.Spec_iff (P := @Flat) (φ := φ)).mp (inferInstance : Flat (Spec.map φ))
  refine ⟨{
    U := ⟨U, hU⟩
    inside := k
    covers := ?_
    t := openCoefficientRestriction h s.t
    regular := actualRegularPrincipalEquation_algebraMap Γ(X, s.U.val) s.t s.regular Γ(X, U)
    generator := ?_
    basic := ?_
    a := openCoefficientRestriction h s.a
    f := openCoefficientRestriction (inf_le_inf_right _ hW) s.f
    pole := ?_ }⟩
  · rintro _ ⟨x, rfl⟩
    change x ∈ σ ⁻¹ᵁ U
    rw [Scheme.preimage_eq_top_of_closedPoint_mem σ hPt]
    exact trivial
  · rw [← σ.ker.map_ideal (V := s.U) (U := ⟨U,hU⟩) h, s.generator]
    change (Ideal.span {s.t}).map (openCoefficientRestriction h) = _
    rw [Ideal.map_span, Set.image_singleton]
  · change X.basicOpen (X.presheaf.map (homOfLE h).op s.t) = _
    rw [X.basicOpen_res, s.basic, ← inf_assoc, inf_eq_left.mpr h]
  · have H := congrArg (openCoefficientRestriction
      (inf_le_inf_right (actualSectionComplement σ) h)) s.pole
    change openCoefficientRestriction _ (openCoefficientRestriction _ s.t *
      openCoefficientRestriction _ s.f) =
        openCoefficientRestriction _ (openCoefficientRestriction _ (1 + s.t * s.a)) at H
    rw [map_mul, res_res, res_res, res_res, map_add, map_one, map_mul] at H
    change openCoefficientRestriction _ (openCoefficientRestriction h s.t) *
      openCoefficientRestriction _ (openCoefficientRestriction _ s.f) =
        openCoefficientRestriction _ (1 + openCoefficientRestriction h s.t *
          openCoefficientRestriction h s.a)
    rw [res_res, res_res, map_add, map_one, map_mul, res_res, res_res]
    exact H

variable [IsNoetherianRing R] [IsLocallyNoetherian Y]
  (q : Y ⟶ Spec (CommRingCat.of R)) [Flat q] [LocallyOfFiniteType q] (c : X ⟶ Y)
  [IsClosedImmersion (σ ≫ c)]

set_option maxHeartbeats 1000000 in
-- Align the closed mark, the nodal quotient line, and the restricted pole over one affine chart.
/-- On a flat nodal target the pole and the line of the dual of the retained
mark have a simultaneous affine neighbourhood over the full local base. -/
theorem actualMarkSimplePole_with_quotientLine (hσ : (σ ≫ c) ≫ q = 𝟙 _)
    (hNodal : ∀ (K : Type) [Field K] (v : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R)),
      AtWorstNodal (pullback.snd q v))
    (B : Y.affineOpens) (s : ActualMarkSimplePole σ (c ⁻¹ᵁ B.val)) :
    ∃ B' : Y.affineOpens, B' ≤ B ∧ Nonempty (ActualMarkSimplePole σ (c ⁻¹ᵁ B'.val)) ∧
      Nonempty (IdealDualCoefficientCokernel ((σ ≫ c).ker.ideal B') ≃ₗ[
        Γ(Y,B'.val) ⧸ (σ ≫ c).ker.ideal B'] Γ(Y,B'.val) ⧸ (σ ≫ c).ker.ideal B') := by
  let x := IsLocalRing.closedPoint R
  obtain ⟨U, hx, ⟨e⟩⟩ := actualNodalSection_lineNeighbourhood_exists q (σ ≫ c) hσ hNodal x
  have hx' : (σ ≫ c) x ∈ B.val := s.inside (s.covers (Set.mem_range_self x))
  obtain ⟨V, hV, hPt, hVU⟩ := exists_isAffineOpen_mem_and_subset
    (show (σ ≫ c) x ∈ U.val ⊓ B.val from ⟨hx, hx'⟩)
  let k : V ≤ B.val := fun _ hz ↦ (hVU hz).2
  let l : V ≤ U.val := fun _ hz ↦ (hVU hz).1
  exact ⟨⟨V,hV⟩, k, s.restrict_exists (show c ⁻¹ᵁ V ≤ c ⁻¹ᵁ B.val from fun _ hz ↦ k hz) hPt,
    ⟨actualClosedMarkLineRestrict (σ ≫ c) (V := ⟨V,hV⟩) (U := U) l e⟩⟩

end WP.AlgebraicGeometry.MarkedCurves
