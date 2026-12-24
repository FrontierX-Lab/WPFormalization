import Papers.WP.Proof.Local.FixedGenusNonsimpleL1.Envelope

/-! Actual nonsimple Eq(19.4) centered L2 and L1 for nonnegative tests.
The first and second moments refer to the SAME source and SAME M. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set Filter MeasureTheory
open scoped Classical BigOperators ENNReal Topology
namespace WP.V5.FixedNonsimpleL1
open WP WP.External WP.Critical WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.Local
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.FixedAHMean WP.V5.NonsimpleL2 WP.V5.DenseNonsimpleMean WP.V5.Stage1.OrbitalEndpoint
open WP.V5.OrbitalPartition WP.V5.NonsimpleFirstMean WP.V5.Stage1.NonsimpleFunctional
variable {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G} (A:AmbientRealization H) (hcA:CompleteAmbient A)
  {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB) (Slices:ClassicalBorderedSlices W0)
  (M:HuangBorderedModuliFamily.{u,v,w} G) (N:NativeBorderedFamilySource Slices M)
  (Top:MulticurveTopology.{u,v,w,z} G H)
include hcA W0 Slices N Top

theorem original_nonsimple_fixed_genus_centered_l2
    (g:ℕ)
    (f:ℝ→ℝ) (T B:ℝ) (hf:HuangTest f T B) (hfn:∀x,0≤f x):
    Tendsto (fun m=>∫X,(nonsimpleOrbital (A.model g m X) f T/(m:ℝ)-
      criticalNonsimpleFunctional M f T)^2 ∂wpProbability G g m) atTop (𝓝 0):=by
  obtain ⟨U,L,hU,hL,hData⟩:=original_fixed_genus_second_moment_envelope A hcA W0 Slices M N Top
    g f T B hf hfn
  exact centered_square_tendsto_of_upper _ _ _ U L
    (original_nonsimple_fixed_genus_first_mean A hcA W0 Slices M N Top g f T B hf hfn).2
    hU hL hData

theorem original_nonsimple_fixed_genus_nonnegative_l1
    (g:ℕ)
    (f:ℝ→ℝ) (T B:ℝ) (hf:HuangTest f T B) (hfn:∀x,0≤f x):
    Tendsto (fun m=>∫X,|nonsimpleOrbital (A.model g m X) f T/(m:ℝ)-
      criticalNonsimpleFunctional M f T| ∂wpProbability G g m) atTop (𝓝 0):=by
  have h2:=original_nonsimple_fixed_genus_centered_l2 A hcA W0 Slices M N Top g f T B hf hfn
  obtain ⟨U,L,_hU,_hL,hData⟩:=original_fixed_genus_second_moment_envelope A hcA W0 Slices M N Top
    g f T B hf hfn
  apply centered_abs_tendsto_of_square _ _ _ h2
  filter_upwards [hData] with m hm
  have :IsProbabilityMeasure (wpProbability G g m):=hm.1
  exact ⟨hm.1,hm.2.1.aestronglyMeasurable,
    (centered_square_integral hm.2.1 hm.2.2.1 (criticalNonsimpleFunctional M f T)).1⟩

end WP.V5.FixedNonsimpleL1
