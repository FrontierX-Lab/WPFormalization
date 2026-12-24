import Papers.WP.Proof.Probability.PoissonIntegralMomentsConstruction

/-! Actual producer of the unchanged Poisson integral moment interface. -/

noncomputable section
namespace WP.Probability

/-- The original bounded compact-prefix integral moment interface holds for the
actual Poisson point-measure law, with no additional hypotheses. -/
theorem poissonIntegralMomentsProducer : WP.External.PoissonIntegralMoments :=
  PoissonIntegral.poissonIntegralMoments_proved

end WP.Probability
