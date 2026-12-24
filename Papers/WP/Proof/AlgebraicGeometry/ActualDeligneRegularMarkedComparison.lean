import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneIntegralChartGauge

/-! The two regular units normalize every marked span between integral affine charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.Prestable WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence

namespace Fresh

variable {R D T : Type} [CommRing R] [CommRing D] [CommRing T]
    [IsDomain R] [IsDomain D] [Algebra ℂ R] [Algebra ℂ D] {g n : ℕ}
    {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1)}
    {G : StableMarkedCurveFamily (Spec (CommRingCat.of D)) g (n + 1)}
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))
    (k : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb G))
    (p : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))
    (q : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of D))
    (e : cartesianStableFamily F p ≅ cartesianStableFamily G q)
    (r : unit (Spec (CommRingCat.of R)) ≅ markedCotangent F (Fin.last n))
    (s : unit (Spec (CommRingCat.of D)) ≅ markedCotangent G (Fin.last n))
    (hr : 2 < 2 * g + n)
    (x : TripleFrame F) (y : TripleFrame (old F h))
    (z : TripleFrame G) (w : TripleFrame (old G k))

local notation "h₁" => stableTest h p
local notation "h₂" => stableTest k q
local notation "γ" => Scheme.ΓSpecIso (CommRingCat.of T)

theorem regularComparison [IsReduced T] [IsLocalRing T] [Algebra ℂ T] :
    (x.read p).transition (z.read q) e *
        Units.map (Spec.preimage p).hom.toMonoidHom (comparisonUnit h x y r hr) *
        (Units.map (Spec.preimage q).hom.toMonoidHom (comparisonUnit k z w s hr))⁻¹ =
      (y.read p).transition (w.read q) (oldIso h₁ h₂ e) *
        Units.map (γ).hom.hom.toMonoidHom (markedCotangentTransition e.hom (Fin.last n) r s) := by
  obtain ⟨u⟩ := complex_frame (cartesianStableFamily F p) h₁ hr
  obtain ⟨v⟩ := complex_frame (cartesianStableFamily G q) h₂ hr
  rw [comparisonUnit_at h x y r hr p u, comparisonUnit_at k z w s hr q v,
    ← pulledFrame_span F G p q (Fin.last n) r s e.hom]
  exact u.gauge_iso (x.read p) (y.read p) (pulledFrame F p (Fin.last n) r) v
    (pulledFrame G q (Fin.last n) s) e (z.read q) (w.read q)

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
