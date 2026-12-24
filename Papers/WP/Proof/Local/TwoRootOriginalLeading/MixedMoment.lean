import Papers.WP.Proof.Local.TwoRootOriginalLeading.Moment
import Papers.WP.Proof.Local.ActualQuenchedSource.Concentration
import Papers.WP.Proof.Local.AnnularSecondMoment.Source

/-! The mixed annular and nonannular term in Appendix W.5, integrated
on the same original WP surface and divided by its true area squared. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v w z
open Set MeasureTheory Filter
open scoped Topology

namespace WP.V5.Stage1.OriginalLeadingPair
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP
open WP.V5.Local.AnnularVariance WP.V5.Local.NonannularSigned WP.V5.Local.ParabolicMean
open WP.V5.Local.ActualFullConcentration WP.V5.Local.FactorialConcentration WP.V5.Stage1.NonannularPrintedMean
open WP.V5.RootLength WP.V5.RawFibre WP.V5.ActualCutFibres WP.V5.ActualSignedFibre

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{0,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
  (SB : SourceBundle A AC.complete_domain) (W0 : ClassicalWPSource SB)
  (MI : MirzakhaniIntegration G H T) (S0 : ClassicalBorderedSlices W0)

variable (F : FibreFamily G)
  (hF : ∀ (g n : ℕ) (st : WP.Stable g n) (Ls : Fin n → ℝ) (hLs : ∀ i, 0 ≤ Ls i)
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
    (rho : MarkedRepresentation (W0.typeData g n st).referencePeripheral Ls),
    F g n st Ls hLs R hR j hj f ((S0.typeSource g n st).toOriginal Ls hLs (toModuli rho)) =
      signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral Ls rho)
        R j (extendWindowTest f.val))

include hF MI in
/-- The original complete mixed moment converges to the product of the
printed nonannular and annular factors. Each signed Borel test retains
its own displacement window and factorial order. Both terms are evaluated
at one WP draw and use its exact physical area. -/
theorem original_annular_nonannular_mixed_limit
    (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m))
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun m => (ns m : ℝ)/(gs m : ℝ)) atTop (𝓝 lam))
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    Tendsto (fun m => ∫ X, originalNonannularStatistic SB (hs m) X R j f.val *
      originalAnnularStatistic A X S k q.val ∂wpProbability G (gs m) (ns m))
      atTop (𝓝 (((lam/(2*Real.pi*(2+lam))) * fullPrintedPlanarFormula F lam R hR j hj f) *
        annularLimit (G := G) lam S k q.val)) := by
  let μ m := wpProbability G (gs m) (ns m)
  let (m : ℕ) : IsProbabilityMeasure (μ m) := source_wp_probability (G := G) (gs m) (ns m) (hs m)
  obtain ⟨C, _, hC⟩ := q.property.2
  have hB (x : WindowTuple S k) : |q.val x| ≤ C := by
    simpa only [Real.norm_eq_abs] using hC x
  have hf := actual_nonannular_signed_centered_l2 SB W0 S0 T gs ns hs hg lam hlam hd R hR j hj f
  have hq := original_annular_centered_variance_zero A T AC SB MI gs ns hs hg lam hlam hd
    S hS k hk q.val q.property.1 C hB
  have hMeanF := actual_nonannular_printed_mean_areascale_tendsto W0 S0 F hF T
    gs ns hs hg lam hlam hd R hR j hj f
  have hMeanQ := actual_annular_area_first_mean A T AC MI gs ns hs hg lam hlam hd
    S hS k hk q.val q.property.1 C hB
  simp only [← original_annular_statistic_eq A _ S k hk q.val] at hMeanQ
  exact mixed_integral_tendsto μ
    (fun m X => originalNonannularStatistic SB (hs m) X R j f.val)
    (fun _ X => originalAnnularStatistic A X S k q.val) _ _
    hf.1 hq.1 hMeanF hMeanQ hf.2 hq.2

end WP.V5.Stage1.OriginalLeadingPair
