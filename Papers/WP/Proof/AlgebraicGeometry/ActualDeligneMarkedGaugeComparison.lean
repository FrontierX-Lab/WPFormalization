import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneArbitraryFrameGauge

/-! Changing to arbitrary bases preserves the actual cotangent correction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.Prestable WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence

namespace Fresh

variable {R : Type} [CommRing R] {g n : ℕ}
    {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1)}
    {h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F)}
    (z : Frame F h) (x : Triple F) (y : Triple (old F h))
    (r : unit (Spec (CommRingCat.of R)) ≅ markedCotangent F (Fin.last n))

variable {G : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1)}
    {k : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb G)}
    (v : Frame G k) (s : unit (Spec (CommRingCat.of R)) ≅ markedCotangent G (Fin.last n))
    (e : F ≅ G)

theorem Frame.gauge_comparison [Nontrivial R]
    (a : Triple G) (b : Triple (old G k)) (c : Rˣ)
    (hc : a.transition v.current (Iso.refl _) * c * (v.normalizer s)⁻¹ =
      b.transition v.previous (Iso.refl _) * 1) :
    x.transition a e * z.gauge x y r * c⁻¹ =
      y.transition b (oldIso h k e) *
        Units.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom.toMonoidHom
          (unitIsoCoefficient (r ≪≫ stableMarkedCotangent_iso e.hom (Fin.last n) ≪≫ s.symm)) := by
  have H := normalized_in_frames h k e z.chart v.chart r s z.extended v.extended
  have E := Triple.span_formula x z.current a v.current e y z.previous b v.previous
    (oldIso h k e) _ c _ _ 1 1 _ (z.gauge_spec x y r) hc H
  rwa [one_mul, inv_one, mul_one] at E

theorem Frame.gauge_iso [Nontrivial R] (a : Triple G) (b : Triple (old G k)) :
    x.transition a e * z.gauge x y r * (v.gauge a b s)⁻¹ =
      y.transition b (oldIso h k e) *
        Units.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom.toMonoidHom
          (unitIsoCoefficient (r ≪≫ stableMarkedCotangent_iso e.hom (Fin.last n) ≪≫ s.symm)) :=
  z.gauge_comparison x y r v s e a b _ (v.gauge_spec a b s)

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
