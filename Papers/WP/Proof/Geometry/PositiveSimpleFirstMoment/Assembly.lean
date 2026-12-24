import Papers.WP.Proof.Geometry.PositiveSimpleFirstMoment.Partition
import Papers.WP.Proof.Geometry.PositiveSimpleFirstMoment.Limit
import Papers.WP.Proof.Geometry.PositivePlanarFirstMoment.Weighted.WaistLimit

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical ENNReal Topology
universe u v w z
namespace WP.V5.Stage1.SimpleFirstMean
open Set Filter MeasureTheory WP.External WP.RandomGeometry
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T)

include T MI in
/-- All three actual finite catalog integrals are legitimate for sufficiently
large genus. The threshold is uniform in n, L, and the bounded Borel test. -/
theorem simpleSum_integrable_and_mean :
    ∃N : ℕ,∀g : ℕ,N≤g → ∀n : ℕ,∀L : ℝ,0≤L →
      ∀f : ℝ→ℝ,Measurable f → ∀C : ℝ,(∀t∈Icc (0 : ℝ) L,|f t|≤C) →
        Integrable (fun X : G.Moduli g n (fun _ => 0) => simpleSum H X L f) (wpProbability G g n) ∧
        (∫X : G.Moduli g n (fun _ => 0),simpleSum H X L f ∂wpProbability G g n)=
          (∫X : G.Moduli g n (fun _ => 0),WP.V5.Stage1.PositivePlanar.Weighted.planarSum H X L f ∂wpProbability G g n)+
          (∫X : G.Moduli g n (fun _ => 0),WP.V5.Stage1.NonseparatingMean.curveSum T X L f ∂wpProbability G g n)+
          (∫X : G.Moduli g n (fun _ => 0),WP.V5.Stage1.PositiveSeparatingMean.curveSum T X L f ∂wpProbability G g n) := by
  obtain ⟨Nn,hNn⟩ := WP.V5.Stage1.NonseparatingMean.weighted_mean_uniform_upper T MI
  obtain ⟨_K,_hK,Np,hNp⟩ := WP.V5.Stage1.PositiveSeparatingMean.weighted_mean_uniform_inverse_genus T MI
  refine ⟨max 2 (max Nn Np),?_⟩
  intro g hg n L hL f hf C hbound
  have hg2 : 2≤g := (le_max_left _ _).trans hg
  have hgn : Nn≤g := (le_max_left _ _).trans ((le_max_right _ _).trans hg)
  have hgp : Np≤g := (le_max_right _ _).trans ((le_max_right _ _).trans hg)
  have hp := WP.V5.Stage1.PositivePlanar.Weighted.planarSum_integrable H T MI (n:=n) hg2 L f hf C hbound
  have hn := (hNn g hgn n L hL f hf C hbound).1
  have hq := (hNp g hgp n L hL f hf C hbound).1
  have he : (fun X : G.Moduli g n (fun _ => 0) => simpleSum H X L f)=
      fun X => WP.V5.Stage1.PositivePlanar.Weighted.planarSum H X L f+
        WP.V5.Stage1.NonseparatingMean.curveSum T X L f+
        WP.V5.Stage1.PositiveSeparatingMean.curveSum T X L f := by
    funext X
    exact simpleSum_eq_three H T (by omega) X L f
  constructor
  · rw [he]
    exact (hp.add hn).add hq
  · have hnp := integral_add hp hn
    have hsum := integral_add (hp.add hn) hq
    simp only [Pi.add_apply] at hnp hsum
    rw [he,hsum,hnp]

include T MI in
/-- Terminal COMPLETE actual simple-curve weighted first mean. Planar,
nonseparating and two-positive-genus pieces are all included, while only
eventual genus/stability follows from the original positive-density regime. -/
theorem all_simple_weighted_first_mean (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (L : ℝ) (hL : 0≤L) (f : ℝ→ℝ) (hf : Measurable f)
    (C : ℝ) (hbound : ∀t∈Icc (0 : ℝ) L,|f t|≤C) :
    Tendsto (fun j =>
      (∫X : G.Moduli (gs j) (ns j) (fun _ => 0),simpleSum H X L f
        ∂wpProbability G (gs j) (ns j))/(gs j : ℝ)) atTop
      (𝓝 (∫t in Icc 0 L,f t*t*WP.V5.Stage1.PositivePlanar.positivePlanarDensity P G lam t)) := by
  have hp := WP.V5.Stage1.PositivePlanar.Weighted.planar_weighted_first_mean H T MI gs ns hg
    lam hlam hdensity L hL f hf C hbound
  have hn := WP.V5.Stage1.NonseparatingMean.weighted_first_mean_zero T MI gs ns hg L hL f hf C hbound
  have hq := WP.V5.Stage1.PositiveSeparatingMean.weighted_first_mean_zero T MI gs ns hg L hL f hf C hbound
  have ht := (hp.add hn).add hq
  simp only [add_zero] at ht
  apply ht.congr'
  obtain ⟨N,hN⟩ := simpleSum_integrable_and_mean H T MI
  filter_upwards [hg.eventually_ge_atTop N] with j hj
  rw [(hN (gs j) hj (ns j) L hL f hf C hbound).2]
  simp only [add_div]

end WP.V5.Stage1.SimpleFirstMean
