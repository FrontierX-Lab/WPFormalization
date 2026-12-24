import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkedGaugeComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFrameSpecializedTransition

/-! Comparison units on local affine tests of an arbitrary chart. -/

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

include h in
theorem stableTest :
    HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb U) :=
  (cartesianStableFamily (old F h) p).stable

def testGauge (z : Frame U (stableTest h p)) : Rˣ :=
  z.gauge (x.read p) (y.read p) (pulledFrame F p (Fin.last n) r)

theorem old_direct :
    oldIso (stableTest h (t ≫ p)) (stableOver U t (stableTest h p)) (direct F p t) =
    direct (old F h) p t := by
  apply Iso.ext_inv
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  rfl

theorem map_testGauge [IsLocalRing R] [Algebra ℂ R] (hr : 2 < 2 * g + n)
    (z : Frame U (stableTest h p)) :
    Units.map (Spec.preimage t).hom.toMonoidHom (testGauge h p x y r z) =
      ((x.read (t ≫ p)).transition (z.current.specialize t (Nat.lt_succ_of_lt hr))
          (direct F p t))⁻¹ *
        (y.read (t ≫ p)).transition (previousTriple (stableTest h p) t hr z.previous)
          (direct (old F h) p t) *
        Units.map (Spec.preimage t).hom.toMonoidHom (z.normalizer
          (pulledFrame F p (Fin.last n) r)) := by
  rw [testGauge, Frame.gauge, map_mul, map_mul, map_inv,
    TripleFrame.specialized_transition p t (Nat.lt_succ_of_lt hr) x]
  apply congrArg (· * _)
  congr 1
  exact TripleFrame.specialized_transition p t hr y z.previous

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
