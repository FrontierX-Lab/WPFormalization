import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalQuadraticWaist.Support
import Papers.WP.Proof.Spectral.Huang.CarrierQuadraticSelector.FiniteCarrierQuadraticSelector

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w
namespace WP.V5.Spectral.NormalQuadraticWaist
open WP WP.External WP.V5.Spectral.RetainedProof
  WP.V5.Spectral.CarrierQuadraticSelectorProof
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource

/-- The complete nonsimple first-coefficient difference selects precisely
its original021 carrier, including the small-support empty case. -/
theorem nonsimple_first_quadratic_same_native {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
    (R : ℕ) (f : ℝ→ℝ) (T B : ℝ) (hf : HuangTest f T B) :
    actualNonsimpleCoefficient G A 2 R 1 f T-
      2*actualNonsimpleCoefficient G A 1 R 1 f T+
        actualNonsimpleCoefficient G A 0 R 1 f T=
      actualCarrierCoefficient G A 0 2 1 (by decide) 2 R 1 f T := by
  rw [nonsimple_first_quadratic_selector]
  by_cases hcut : 1 ≤ ⌊2*T/Real.pi⌋₊
  · rw [ite_eq_left hcut]
  · rw [ite_eq_right hcut]
    symm
    exact carrier_coefficient_above_support G H A Bsrc Wsrc Dsrc 0 2 1 (by decide) 2 R 1 f T B
      (by decide) hf (by
        unfold carrierComplexity
        norm_num only
        exact Nat.lt_one_of_floor_lt_one (by omega))

end WP.V5.Spectral.NormalQuadraticWaist
