import Papers.WP.Proof.RandomGeometry.V5BCNative.NativeTVApplication.ChildTail

/-! Instantiate the already OWN DCT and total-variation proofs on the SAME
native laws, with their actual now-proved q and child-tail hypotheses. These
are native full-decoration results, not WP area-root identifications. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace WP.V5.Brownian.BC.NativeTVApplication
open WP.V5.Brownian.BC.Geometry Common VertexRoot StarFactor ChildLaw RootEnvelope NativeLawClosure OrdinaryOffspring

theorem native_rootNormalizer_asymptotic :
    Tendsto (fun n : ℕ => (rootNormalizer n).toReal/
      (expectedChildren.toReal*(ordinaryLeafMass n).toReal)) atTop (𝓝 (1:ℝ)) := by
  letI := ordinaryChildLaw_probability
  obtain ⟨C,hC,hF⟩ := ordinaryLeafMass_uniform_power_bound
  exact RootNormalizer.native_root_normalizer_asymptotic native_biased_mass_ne_top native_rootFiveHalves_ne_top
    childTailConstant childTailConstant_pos ordinaryLeafMass_regularVariation C hC.le hF

def nativeTailTotalVariation (k : ℕ) : ℝ :=
  letI := ordinaryChildLaw_probability
  RootTV.tailTotalVariation native_biased_mass_ne_top native_rootFiveHalves_ne_top k

theorem nativeTailTotalVariation_tendsto :
    Tendsto nativeTailTotalVariation atTop (𝓝 (0:ℝ)) := by
  letI := ordinaryChildLaw_probability
  obtain ⟨C,hC,hF⟩ := ordinaryLeafMass_uniform_power_bound
  exact RootTV.tailTotalVariation_tendsto native_biased_mass_ne_top native_rootFiveHalves_ne_top
    childTailConstant childTailConstant_pos ordinaryLeafMass_regularVariation C hC.le hF

end WP.V5.Brownian.BC.NativeTVApplication
