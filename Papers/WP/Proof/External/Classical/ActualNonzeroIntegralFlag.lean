import Papers.WP.Proof.External.Classical.ActualIntegralSectionCut

/-! Iterate integral sections only at nonzero positions of a mixed polynomial. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra ℝ A]
    {W : Scheme.{0}} {q : W ⟶ Spec (CommRingCat.of K)}

open WP.Geometry.ModuleHomSheaf.UnitPullback

variable {L M : W.Modules} {J : CartierPairing A q} {x y : A}
    {T R S : Scheme.{0}} {t : T ⟶ W}

variable [IsProper q] [Infinite K] [IsIntegral W]

/-- Every intermediate pairing remains nonzero. Dimension upper bounds
drop by regularity, and the lower bound needed to choose the next integral
member follows from disjoint moving sections in dimension at most one. -/
theorem nonzero_integral_flag (hx : J.represents L x) (hy : J.represents M y)
    (ho : J.represents (unit W) 0) (hl : HasSectionCover L) (hm : HasSectionCover M)
    (sl : IntegralSectionsAboveCurve L) (sm : IntegralSectionsAboveCurve M)
    (m n r : ℕ) (z : A)
    (hd : topologicalKrullDim W ≤ ((m + n + r : ℕ) : WithBot ℕ∞))
    (hn : J.integral (𝟙 W) (x ^ m * y ^ n * (x * y * z)) ≠ 0) :
    ∃ (T : Scheme.{0}) (t : T ⟶ W), TwoLineFlag L M m n t ∧ IsIntegral T ∧
      topologicalKrullDim T ≤ ↑r ∧ J.integral t (x * y * z) ≠ 0 := by
  induction m generalizing r z with
  | zero =>
    induction n generalizing r z with
    | zero => exact ⟨W, 𝟙 W, .nil, inferInstance, by simpa using hd, by simpa using hn⟩
    | succ n ih =>
      rw [show 0 + (n + 1) + r = 0 + n + (r + 1) by omega] at hd
      rw [show x ^ 0 * y ^ (n + 1) * (x * y * z) =
        x ^ 0 * y ^ n * (x * y * (y * z)) by ring] at hn
      obtain ⟨T, t, f, hi, ht, hz⟩ := ih (r + 1) (y * z) hd hn
      let _ := f.flag.isClosedImmersion
      have ht' := CartierPairing.above_curve_of_nonzero hx hy ho hl hm hz
      obtain ⟨R, a, hr, ha, he, ea, dr⟩ := sm.cut (q := q) (t := t) ht' ht
      refine ⟨R, a ≫ t, .right t a f ha he ea, hr, dr, ?_⟩
      rw [hy t a he ea, show y * (x * y * z) = x * y * (y * z) by ring]
      exact hz
  | succ m ih =>
    rw [show m + 1 + n + r = m + n + (r + 1) by omega] at hd
    rw [show x ^ (m + 1) * y ^ n * (x * y * z) =
      x ^ m * y ^ n * (x * y * (x * z)) by ring] at hn
    obtain ⟨T, t, f, hi, ht, hz⟩ := ih (r + 1) (x * z) hd hn
    let _ := f.flag.isClosedImmersion
    have ht' := CartierPairing.above_curve_of_nonzero hx hy ho hl hm hz
    obtain ⟨R, a, hr, ha, he, ea, dr⟩ := sl.cut (q := q) (t := t) ht' ht
    refine ⟨R, a ≫ t, .left t a f ha he ea, hr, dr, ?_⟩
    rw [hx t a he ea, show x * (x * y * z) = x * y * (x * z) by ring]
    exact hz

end WP.NefFoundations
