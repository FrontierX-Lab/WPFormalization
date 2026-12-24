import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkedSpanFormula

/-! Over a local complex algebra the normalized comparison needs no intermediate frames. -/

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

theorem local_comparison_on_span [IsLocalRing T] [Algebra ℂ T] :
    (x.current.specialize p ρ).transition (y.current.specialize q ρ) e
        * Units.map (Spec.preimage p).hom.toMonoidHom (x.normalizer r)
        * (Units.map (Spec.preimage q).hom.toMonoidHom (y.normalizer s))⁻¹ =
      (previousTriple h p hr x.previous).transition (previousTriple k q hr y.previous)
        (oldIso h₁ h₂ e) * Units.map (γ).hom.hom.toMonoidHom
          (markedCotangentTransition e.hom (Fin.last n) r s) := by
  obtain ⟨u⟩ := complex_frame (cartesianStableFamily F p) h₁ hr
  obtain ⟨v⟩ := complex_frame (cartesianStableFamily G q) h₂ hr
  exact comparison_on_span h k p q e r s hr x y u v

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
