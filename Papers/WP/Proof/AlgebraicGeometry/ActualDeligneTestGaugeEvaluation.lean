import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneTestFrameGaugeNatural

/-! A prescribed target test and arbitrary adapted frame give the same specialization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.Prestable WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence

namespace Fresh

variable {R T : Type} [CommRing R] [CommRing T] {g n : ℕ} {S : Scheme.{0}}
    {F : StableMarkedCurveFamily S g (n + 1)}
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))
    (p : Spec (CommRingCat.of R) ⟶ S)
    (t : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))
    (x : TripleFrame F) (y : TripleFrame (old F h))
    (r : unit S ≅ markedCotangent F (Fin.last n))

local notation "U" => cartesianStableFamily F p
local notation "V" => cartesianStableFamily F (t ≫ p)
local notation "W" => cartesianStableFamily U t

theorem testGauge_to [IsLocalRing R] [Algebra ℂ R] [IsLocalRing T] [Algebra ℂ T]
    (hr : 2 < 2 * g + n) (q : Spec (CommRingCat.of T) ⟶ S) (he : q = t ≫ p)
    (z : Frame U (stableTest h p)) (v : Frame (cartesianStableFamily F q) (stableTest h q)) :
    Units.map (Spec.preimage t).hom.toMonoidHom (testGauge h p x y r z) =
      testGauge h q x y r v := by
  subst q
  exact testGauge_natural h p t x y r hr z v

theorem testGauge_independent [IsLocalRing R] [Algebra ℂ R]
    (hr : 2 < 2 * g + n) (z v : Frame U (stableTest h p)) :
    testGauge h p x y r z = testGauge h p x y r v := by
  have he := testGauge_to h p (𝟙 _) x y r hr p (Category.id_comp _).symm z v
  rw [Spec.preimage_id] at he
  exact he

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
