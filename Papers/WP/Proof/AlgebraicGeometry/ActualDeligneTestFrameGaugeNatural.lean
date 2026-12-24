import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneTestFrameGauge
import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePulledMarkedFrameDirect

/-! The local comparison unit is independent of intermediate frame choices on a further test. -/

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

theorem testGauge_natural [IsLocalRing R] [Algebra ℂ R] [IsLocalRing T] [Algebra ℂ T]
    (hr : 2 < 2 * g + n)
    (z : Frame U (stableTest h p)) (v : Frame V (stableTest h (t ≫ p))) :
    Units.map (Spec.preimage t).hom.toMonoidHom (testGauge h p x y r z) =
      testGauge h (t ≫ p) x y r v := by
  obtain ⟨w⟩ := complex_frame W (stableOver U t (stableTest h p)) hr
  have H := v.gauge_comparison (x.read (t ≫ p)) (y.read (t ≫ p))
    (pulledFrame F (t ≫ p) (Fin.last n) r) w
    (pulledFrame U t (Fin.last n) (pulledFrame F p (Fin.last n) r)) (direct F p t)
    (z.current.specialize t (Nat.lt_succ_of_lt hr))
    (previousTriple (stableTest h p) t hr z.previous)
    _ (on_pullback (stableTest h p) t hr (pulledFrame F p (Fin.last n) r) z w)
  rw [← Iso.trans_assoc, pulledFrame_direct, Iso.self_symm_id, old_direct h p t] at H
  have hc : unitIsoCoefficient (Iso.refl (unit (Spec (CommRingCat.of T)))) = 1 := rfl
  rw [hc, map_one] at H
  rw [map_testGauge h p t x y r hr z]
  apply gauge_unique
  rwa [one_mul, inv_one, mul_one]

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
