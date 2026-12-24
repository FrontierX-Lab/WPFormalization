import Papers.WP.Proof.Geometry.ActualFixedPositiveSimpleL1.Diverging
import Papers.WP.Proof.Geometry.ActualSphereSimpleFullL1.Source
import Papers.WP.Proof.Local.CuspDominatedNonsimple.Subsequence

/-! Every varying-genus cusp-dominated sequence of the ORIGINAL complete
simple primitive/repetition statistic. The sphere is a genuine separate
actual two-curve proof; no genus-zero ratio convention is used. -/
noncomputable section
set_option autoImplicit false
open scoped Topology
universe u v w z
namespace WP.V5.PositiveFixedSimple
open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
open WP.External.ShortFillingGeometry WP.External.HyperbolicPacking WP.V5.Local.Joint
open WP.V5.Stage1.SimpleFirstMean WP.V5.Stage1.SmallWaist WP.V5.DenseSimple WP.V5.FixedSimple
open WP.V5.Stage1.OrbitalEndpoint WP.V5.CuspDominatedNS
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G)
  (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
  (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
  (B : SourceBundle A AC.complete_domain)

include B MI in
/-- All positive repetitions, ALL signed bounded-Borel Huang tests including
f(0) nonzero, arbitrary genera 0/1/2 or varying: actual WP L1 after 1/n. -/
theorem original_full_simple_cusp_dominated_l1 (gs ns : ℕ→ℕ)
    (hn : Tendsto ns atTop atTop)
    (hr : Tendsto (fun i=>(gs i:ℝ)/(ns i:ℝ)) atTop (𝓝 0))
    (f : ℝ→ℝ) (T0 C : ℝ) (hf : WP.V5.Spectral.HuangTest f T0 C) :
    (∀ᶠi in atTop,Integrable (fun X : G.Moduli (gs i) (ns i) (fun _=>0) =>
      fullStatistic H f X/(ns i:ℝ)) (wpProbability G (gs i) (ns i))) ∧
    Tendsto (fun i=>∫X : G.Moduli (gs i) (ns i) (fun _=>0),
      |fullStatistic H f X/(ns i:ℝ)-criticalSimpleFunctional P G f|
        ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
  refine ⟨(original_simple_cusp_dominated_first_mean H T MI gs ns hn hr f T0 C hf).1,?_⟩
  apply tendsto_of_subseq_tendsto
  intro psi hpsi
  rcases constant_subsequence_or_tendsto (fun i=>gs (psi i)) with ⟨c,phi,hphi,hconst⟩|hg
  · refine ⟨phi,?_⟩
    have hfixed : Tendsto (fun n : ℕ => ∫X : G.Moduli c n (fun _=>0),
        |fullStatistic H f X/(n:ℝ)-criticalSimpleFunctional P G f|
          ∂wpProbability G c n) atTop (𝓝 0) := by
      by_cases hc : c=0
      · subst c
        exact (WP.V5.SphereSimpleFull.original_sphere_full_simple_orbital_l1
          H T MI A AC B f T0 C hf).2
      · exact (original_positive_fixed_full_simple_orbital_l1
          H T MI A AC B c (by omega) f T0 C hf).2
    have h := hfixed.comp (hn.comp (hpsi.comp hphi))
    apply h.congr'
    filter_upwards [] with i
    dsimp only [Function.comp_def]
    rw [hconst i]
  · refine ⟨id,?_⟩
    simpa only [id_eq] using
      (original_diverging_full_simple_borel_l1 H T MI A AC B
        (fun i=>gs (psi i)) (fun i=>ns (psi i)) hg (hn.comp hpsi) (hr.comp hpsi)
        f T0 C hf).2

end WP.V5.PositiveFixedSimple
