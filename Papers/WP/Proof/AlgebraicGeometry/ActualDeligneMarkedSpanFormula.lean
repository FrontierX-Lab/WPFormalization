import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneCotangentFrameIso
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkedFramePullNormalization
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneTripleSpanFormula

/-! The comparison on a span uses the geometric marked cotangent transition. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.Prestable WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence

namespace Fresh

variable {R D T : Type} [CommRing R] [CommRing D] [CommRing T] {g n : ℕ}
    {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1)}
    {G : StableMarkedCurveFamily (Spec (CommRingCat.of D)) g (n + 1)}
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))
    (k : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb G))
    (p : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))
    (q : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of D))
    (e : cartesianStableFamily F p ≅ cartesianStableFamily G q)
    (r : unit (Spec (CommRingCat.of R)) ≅ markedCotangent F (Fin.last n))
    (s : unit (Spec (CommRingCat.of D)) ≅ markedCotangent G (Fin.last n))
    [IsLocalRing R] [Algebra ℂ R] [IsLocalRing D] [Algebra ℂ D]
    (hr : 2 < 2 * g + n)
    (x : Frame F h) (y : Frame G k)

local notation "ρ" => Nat.lt_succ_of_lt hr
local notation "h₁" => stableOver F p h
local notation "h₂" => stableOver G q k
local notation "ψ₁" => pulledFrame F p (Fin.last n) r
local notation "ψ₂" => pulledFrame G q (Fin.last n) s
local notation "γ" => Scheme.ΓSpecIso (CommRingCat.of T)

theorem comparison_on_span [Nontrivial T]
    (u : Frame (cartesianStableFamily F p) h₁)
    (v : Frame (cartesianStableFamily G q) h₂) :
    (x.current.specialize p ρ).transition (y.current.specialize q ρ) e
        * Units.map (Spec.preimage p).hom.toMonoidHom (x.normalizer r)
        * (Units.map (Spec.preimage q).hom.toMonoidHom (y.normalizer s))⁻¹ =
      (previousTriple h p hr x.previous).transition (previousTriple k q hr y.previous)
        (oldIso h₁ h₂ e) * Units.map (γ).hom.hom.toMonoidHom
          (markedCotangentTransition e.hom (Fin.last n) r s) := by
  have H := normalized_in_frames h₁ h₂ e u.chart v.chart ψ₁ ψ₂ u.extended v.extended
  rw [pulledFrame_span] at H
  have E := Triple.span_formula
    (x.current.specialize p ρ) u.current (y.current.specialize q ρ) v.current e
    (previousTriple h p hr x.previous) u.previous (previousTriple k q hr y.previous)
    v.previous (oldIso h₁ h₂ e) _ _ (u.normalizer ψ₁) (v.normalizer ψ₂) 1 1 _
    (on_pullback h p hr r x u) (on_pullback k q hr s y v) H
  rwa [one_mul, inv_one, mul_one] at E

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
