import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneForgetfulPullInFrames
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkedPullbackFrames

/-! Induced cotangent frames turn the pullback comparison into a unit normalization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace Fresh

variable {R T : Type} [CommRing R] [CommRing T] {g n : ℕ}
    {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1)}
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))
    (t : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))
    (x : Chart F h) (y : Chart (cartesianStableFamily F t) (stableOver F t h))

open ArbitraryLogarithmic

local notation "a₀" => alongBase h t
local notation "v₀" => Transport.target a₀ x y

variable [IsLocalRing R] [Algebra ℂ R]
    (hr : 2 < 2 * g + n)

local notation "G" => cartesianStableFamily F t
local notation "k" => stableOver F t h

open WP.Geometry.IntrinsicConormalMatching.Coherence

variable (r : unit (Spec (CommRingCat.of R)) ≅ markedCotangent F (Fin.last n))

def Frame.normalizer {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1)}
    {h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F)}
    (z : Frame F h) (a : unit (Spec (CommRingCat.of R)) ≅ markedCotangent F (Fin.last n)) :
    Rˣ := z.chart.scale ^ 2 * z.chart.psiUnit a

theorem on_pullback [Nontrivial T] (z : Frame F h) (v : Frame G k) :
    (z.current.specialize t (Nat.lt_succ_of_lt hr)).transition v.current (Iso.refl G) *
        Units.map (Spec.preimage t).hom.toMonoidHom (z.normalizer r) *
          (v.normalizer (pulledFrame F t (Fin.last n) r))⁻¹ =
      (previousTriple h t hr z.previous).transition v.previous (Iso.refl (old G k)) * 1 := by
  let _ := stableMarkedCotangent_baseChangeMap_isIso F t (Fin.last n)
  have H := normalized_pull_in_frames h t z.chart v.chart r
    (pulledFrame F t (Fin.last n) r) hr z.extended v.extended
  dsimp only at H
  rw [pulledFrame_identity, map_one] at H
  exact H

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
