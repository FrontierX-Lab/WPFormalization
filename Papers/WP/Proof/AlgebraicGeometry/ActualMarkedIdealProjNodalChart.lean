import Papers.WP.Proof.AlgebraicGeometry.ActualIdealDualRelativeProjAffineFlatChange
import Papers.WP.Proof.AlgebraicGeometry.ActualIncidenceProjAffineChartDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedIncidenceIntrinsicProj

/-! Comparing the original global marking-ideal projectivization with the actual nodal expansion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} [IsLocallyNoetherian X] [IsAffineHom (pullback.diagonal (terminal.from X))]
  (I : X.IdealSheafData) (U : X.affineOpens)

private abbrev R := Γ(X, U.val)

variable {B : Type} [CommRing B] (u v : B)

local instance nodalChartOriginalRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (UniversalSmoothing.NodeTensor.CoordinateRing B (u * v)))

variable (T : Type) [CommRing T] [Algebra (R U) T] [Module.Flat (R U) T]
  [Algebra (OriginalRing u v) T] [Module.Flat (OriginalRing u v) T]

private abbrev J := (I.ideal U).map (algebraMap (R U) T)

private abbrev originalAffineMap : Spec (CommRingCat.of T) ⟶ X :=
  Spec.map (CommRingCat.ofHom (algebraMap (R U) T)) ≫ U.property.fromSpec

private abbrev nodalAffineMap : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of (OriginalRing u v)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (OriginalRing u v) T))

omit [IsLocallyNoetherian X] [IsAffineHom (pullback.diagonal (terminal.from X))]
  [Algebra (R U) T] [Module.Flat (R U) T] in
private theorem nodalIntrinsicComp_exists (L : Ideal T)
    (h : L = extendedMarkedNodeIdeal u v T) :
    ∃ e : intrinsicSymmetricProj T (Module.Dual T L) ≅ expandedEtaleChart u v (nodalAffineMap u v T),
      e.hom ≫ expandedEtaleChart_toOriginal u v (nodalAffineMap u v T) =
        intrinsicSymmetricProj_toBase T (Module.Dual T L) := by
  subst L
  obtain ⟨d, hd⟩ := actualMarkedIncidenceIntrinsicProj_exists u v T
  refine ⟨d ≪≫ extendedMarkedNodeIncidenceProj_expandedIso u v T, ?_⟩
  change (d.hom ≫ extendedMarkedNodeIncidenceProj_toExpanded u v T) ≫
    expandedEtaleChart_toOriginal u v (nodalAffineMap u v T) = _
  rw [Category.assoc, extendedMarkedNodeIncidenceProj_toExpanded_snd, hd]

/-- On a common flat affine chart carrying the same actual marked ideal from both sides,
the original global Proj is Cartesian with the genuine standard nodal expansion. -/
theorem actualIdealDualRelativeProj_nodalChart_isPullback
    (h : J I U T = extendedMarkedNodeIdeal u v T) :
    ∃ f : expandedEtaleChart u v (nodalAffineMap u v T) ⟶ actualIdealDualRelativeProj I,
      IsPullback f (expandedEtaleChart_toOriginal u v (nodalAffineMap u v T))
        (actualIdealDualRelativeProj_toBase I) (originalAffineMap U T) := by
  obtain ⟨e, he⟩ := nodalIntrinsicComp_exists u v T (J I U T) h
  let p := actualIdealDualRelativeProj_affineFlatChange I U T
  let q := expandedEtaleChart_toOriginal u v (nodalAffineMap u v T)
  have h' := actualIdealDualRelativeProj_affineFlatChange_isPullback I U T
  refine ⟨e.inv ≫ p, h'.of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)⟩
  · simp [p]
  · simpa only [Iso.refl_hom, Category.comp_id, q] using he.symm

end WP.AlgebraicGeometry.MarkedCurves
