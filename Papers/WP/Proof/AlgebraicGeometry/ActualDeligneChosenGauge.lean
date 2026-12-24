import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneTestGaugeEvaluation
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneLocalTestRegularUnit

/-! A natural choice of the comparison coefficient on local ring points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.Prestable WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence

namespace Fresh

variable {R : Type} [CommRing R] [Algebra ℂ R] {g n : ℕ}
    {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1)}
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))
    (x : TripleFrame F) (y : TripleFrame (old F h))
    (r : unit (Spec (CommRingCat.of R)) ≅ markedCotangent F (Fin.last n))
    (hr : 2 < 2 * g + n)

variable {C D : Type} [CommRing C] [IsLocalRing C] [CommRing D] [IsLocalRing D]
    (f : R →+* C) (u : C →+* D)
local notation "p" => Spec.map (CommRingCat.ofHom f)
local notation "t" => Spec.map (CommRingCat.ofHom u)

def localFrame : Frame (cartesianStableFamily F p) (stableTest h p) := by
  let : Algebra ℂ C := (f.comp (algebraMap ℂ R)).toAlgebra
  exact (complex_frame (cartesianStableFamily F p) (stableTest h p) hr).some

def localGauge : Cˣ :=
  testGauge h p x y r (localFrame h hr f)

theorem localGauge_natural :
    Units.map u.toMonoidHom (localGauge h x y r hr f) =
      localGauge h x y r hr (u.comp f) := by
  let : Algebra ℂ C := (f.comp (algebraMap ℂ R)).toAlgebra
  let : Algebra ℂ D := ((u.comp f).comp (algebraMap ℂ R)).toAlgebra
  have he : Spec.map (CommRingCat.ofHom (u.comp f)) = t ≫ p :=
    Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom u)
  have H := testGauge_to h p t x y r hr _ he (localFrame h hr f) (localFrame h hr (u.comp f))
  rw [Spec.preimage_map] at H
  exact H

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
