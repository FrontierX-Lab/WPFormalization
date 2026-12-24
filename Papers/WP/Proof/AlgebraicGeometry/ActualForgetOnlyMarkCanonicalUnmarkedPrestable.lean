import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalGluedFieldNodal

/-! The original contracted scheme as an unmarked prestable curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] {g : ℕ}
    (s : S ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily S g 1) (h : 2 < 2 * g)

private abbrev q := actualForgetOnlyMarkCanonicalAffineGluedProjection s F h

private abbrev rankComparison
    (K : Type) [Field K] [IsAlgClosed K] (y : Spec (CommRingCat.of K) ⟶ S) :
    Module.finrank K (nativeStructureCohomology (pullback.snd (q s F h) y) 1) =
      Module.finrank K (nativeStructureCohomology (pullback.snd F.prestable.projection y) 1) :=
  (actualForgetOnlyMarkCanonicalGlued_geometricFibreInvariants s F h K y).2

/-- The original unmarked contraction is a prestable family of the same genus. -/
def actualForgetOnlyMarkCanonical_unmarkedPrestable : PointedPrestableFamily S g 0 :=
  actualForgetOnlyMarkCanonicalGlued_prestable s F h
    (actualForgetOnlyMarkCanonicalGlued_fieldNodal s F h) (rankComparison s F h)

private abbrev P := actualForgetOnlyMarkCanonical_unmarkedPrestable s F h

set_option maxRecDepth 5300 in
set_option maxHeartbeats 7300000 in
-- Both enumerations must be compared on the actual geometric fibres.
/-- Each normalized component of the resulting family is obtained from an original
component with positive unmarked degree, with all original branches accounted for. -/
theorem actualForgetOnlyMarkCanonical_unmarkedNormalizedComparison
    (K : Type) [Field K] [IsAlgClosed K] (y : Spec (CommRingCat.of K) ⟶ S) :
    letI : CharZero K := actualPointedPrestableGeometricFibre_charZero y (s ≫ Spec.algebraMap ℚ ℂ)
    letI : IsReduced (pullback F.prestable.projection y) :=
      actualPointedPrestableGeometricFibre_isReduced F.prestable y
    letI : IsReduced (pullback (P s F h).projection y) :=
      actualPointedPrestableGeometricFibre_isReduced (P s F h) y
    letI : AlgebraicGeometry.IsNoetherian (pullback F.prestable.projection y) :=
      actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
    letI : AlgebraicGeometry.IsNoetherian (pullback (P s F h).projection y) :=
      actualPointedPrestableGeometricFibre_isNoetherian (P s F h) y
    letI : IsProper (pullback.snd F.prestable.projection y) :=
      (F.prestable.geometricFibres K y).proper
    letI : IsProper (pullback.snd (P s F h).projection y) :=
      ((P s F h).geometricFibres K y).proper
    ∃ (m n : ℕ) (e : Fin (m + 1) ≃ IrreducibleComponent (pullback F.prestable.projection y))
      (f : Fin (n + 1) ≃ IrreducibleComponent (pullback (P s F h).projection y)),
      ActualUnmarkedNormalizedStabilityComparison
        (pullback.snd F.prestable.projection y) (pullback.snd (P s F h).projection y) e f := by
  let B := F.prestable.geometricFibres K y
  let D := (P s F h).geometricFibres K y
  let _ : CharZero K := actualPointedPrestableGeometricFibre_charZero y (s ≫ Spec.algebraMap ℚ ℂ)
  let _ : IsReduced (pullback F.prestable.projection y) :=
    actualPointedPrestableGeometricFibre_isReduced F.prestable y
  let _ : IsReduced (pullback (P s F h).projection y) :=
    actualPointedPrestableGeometricFibre_isReduced (P s F h) y
  let _ : AlgebraicGeometry.IsNoetherian (pullback F.prestable.projection y) :=
    actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
  let _ : AlgebraicGeometry.IsNoetherian (pullback (P s F h).projection y) :=
    actualPointedPrestableGeometricFibre_isNoetherian (P s F h) y
  let _ : IsProper (pullback.snd F.prestable.projection y) := B.proper
  let _ : IsProper (pullback.snd (P s F h).projection y) := D.proper
  let _ : ConnectedSpace ↥(pullback (P s F h).projection y) :=
    actualPointedPrestableGeometricFibre_connectedSpace (P s F h) y
  obtain ⟨m, ⟨e⟩⟩ :=
    exists_actualPointedPrestableGeometricFibre_componentEnumeration F.prestable y
  obtain ⟨n, ⟨f⟩⟩ :=
    exists_actualPointedPrestableGeometricFibre_componentEnumeration (P s F h) y
  refine ⟨m, n, e, f, ?_⟩
  exact (ActualUnmarkedFibreComparison.on_original (pullback.snd F.prestable.projection y)
    (pullback.snd (P s F h).projection y)
    (actualForgetOnlyMarkCanonicalGlued_geometricComparison s F h K y)
    B.nodal B.dimension.le D.dimension.le e f).2.2

end WP.AlgebraicGeometry.MarkedCurves
