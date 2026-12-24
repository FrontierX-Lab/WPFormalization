import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginWPGenericGeometry
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPCurveGeometry

/-! The actual original genus-zero WP law uses the same canonical
positive cusp source and the literal almost-everywhere origin geometry. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped BigOperators
open WP WP.External WP.V5.GenuineChildCut WP.V5.Local.WPSource

namespace WP.V5.Brownian.BC

/-- The original canonical genus-zero WP measure is supported almost surely
on its actual labelled cubic and single-orbit retained cusp geometry. -/
theorem actual_canonical_wp_ae_origin_cubic_and_single_retained_orbit
    {Ψ : PsiTheory} (I : IntersectionRealization.{0} Ψ)
    (h : ∀ (g n : ℕ) (L : Fin n → ℝ), Stable g n → (∀ i, 0 ≤ L i) →
      let D := I.classes g n
      (actualWPModuliMeasure g n L univ).toReal =
        D.integral ((D.wpClass + ∑ i, (L i ^ 2 / 2) • D.psi i) ^ dimension g n) /
          (dimension g n).factorial)
    (n : ℕ) (st : Stable 0 n) :
    let S := (actualCanonicalPositiveWPSource I h).typeData 0 n st
    ∀ᵐ X ∂actualWPModuliMeasure 0 n (fun _ => 0),
      ActualOriginGenericLabelledGeometry (S.sourceCusps X) := by
  have hn : 3 ≤ n := by
    unfold Stable at st
    omega
  exact actual_wp_ae_origin_cubic_and_single_retained_orbit
    ((actualCanonicalPositiveWPSource I h).typeData 0 n st) hn

end WP.V5.Brownian.BC
