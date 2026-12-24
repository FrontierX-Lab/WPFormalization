import Papers.WP.Proof.RandomGeometry.V5BCNative.NativeTVApplication.NativeLimits

/-! Exact-marginal marked coupling of the SAME actual native complete
laws, instantiated with the proved actual tails and moments. Existence uses
only the already documented independent standard-Borel maximal-coupling input. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace WP.V5.Brownian.BC.NativeTVApplication
open WP.V5.Brownian.BC.Geometry Common VertexRoot StarFactor ChildLaw RootEnvelope NativeLawClosure OrdinaryOffspring

def nativeMarkedCoupling (k : ℕ) : ProbabilityMeasure (CompleteWithCemetery × CompleteWithCemetery) :=
  letI := ordinaryChildLaw_probability
  RootTV.markedCoupling native_biased_mass_ne_top native_rootFiveHalves_ne_top k

theorem nativeMarkedCoupling_first (k : ℕ) :
    (nativeMarkedCoupling k).toMeasure.map Prod.fst=finiteCompleteLaw (k+2) := by
  letI := ordinaryChildLaw_probability
  exact RootTV.markedCoupling_first native_biased_mass_ne_top native_rootFiveHalves_ne_top k

theorem nativeMarkedCoupling_second (k : ℕ) :
    (nativeMarkedCoupling k).toMeasure.map Prod.snd=infiniteCompleteDecorationLaw.map Sum.inr := by
  letI := ordinaryChildLaw_probability
  exact RootTV.markedCoupling_second native_biased_mass_ne_top native_rootFiveHalves_ne_top k

theorem nativeMarkedCoupling_failure_eq_tv (k : ℕ) :
    (nativeMarkedCoupling k).toMeasure.real {p | p.1≠p.2}=nativeTailTotalVariation k := by
  letI := ordinaryChildLaw_probability
  exact RootTV.markedCoupling_failure_eq_tv native_biased_mass_ne_top native_rootFiveHalves_ne_top k

theorem nativeMarkedCoupling_failure_tendsto :
    Tendsto (fun k => (nativeMarkedCoupling k).toMeasure.real {p | p.1≠p.2}) atTop (𝓝 (0:ℝ)) := by
  simpa only [nativeMarkedCoupling_failure_eq_tv] using nativeTailTotalVariation_tendsto

end WP.V5.Brownian.BC.NativeTVApplication
