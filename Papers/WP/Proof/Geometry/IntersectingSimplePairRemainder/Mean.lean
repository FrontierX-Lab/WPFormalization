import Papers.WP.Proof.Geometry.IntersectingSimplePairRemainder.Measurable

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical BigOperators Topology
universe u v w z
namespace WP.V5.Stage1.IntersectingPairs
open Set Filter MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.V5.Local.Joint
open WP.V5.Stage1.SimplePairs WP.V5.Stage1.SimpleFirstMean
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
  (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
  (B : SourceBundle A AC.complete_domain) (MI : MirzakhaniIntegration G H T)

include B MI in
/-- Genuine actual intersecting-pair integrability and absolute mean
bound from the true count injection plus the completed ALLsimple one-edge
mean. All n and every physical test follow one genus threshold. -/
theorem weighted_mean_bound (L : ℝ) (hL : 0≤L) :
    ∃K : ℕ,∃N : ℕ,∀g : ℕ,N≤g → ∀n : ℕ,∀f1 f2 : ℝ→ℝ,
      Measurable f1 → Measurable f2 → ∀C1 C2 : ℝ,
      (∀t∈Icc (0 : ℝ) L,|f1 t|≤C1) → (∀t∈Icc (0 : ℝ) L,|f2 t|≤C2) →
        Integrable (fun X : G.Moduli g n (fun _ => 0) =>
          weightedSum H T X L (fun R => f1 (R 0)*f2 (R 1))) (wpProbability G g n) ∧
        (∫X : G.Moduli g n (fun _ => 0),|weightedSum H T X L (fun R => f1 (R 0)*f2 (R 1))|
          ∂wpProbability G g n)≤
          ((K : ℝ)*(C1*C2))*(∫X : G.Moduli g n (fun _ => 0),simpleSum H X L (fun _ => 1) ∂wpProbability G g n) := by
  obtain ⟨K,hK⟩ := uniform_pointwise_bound H T A AC L hL
  obtain ⟨Nm,hNm⟩ := weightedSum_eventual_measurability H T MI
  obtain ⟨Ns,hNs⟩ := simpleSum_integrable_and_mean H T MI
  refine ⟨K,max 3 (max Nm Ns),?_⟩
  intro g hg n f1 f2 hf1 hf2 C1 C2 h1 h2
  have hg3 : 3≤g := (le_max_left _ _).trans hg
  have hgm : Nm≤g := (le_max_left _ _).trans ((le_max_right _ _).trans hg)
  have hgs : Ns≤g := (le_max_right _ _).trans ((le_max_right _ _).trans hg)
  have hs : WP.Stable g n := by unfold WP.Stable;omega
  have hC1 : 0≤C1 := (abs_nonneg (f1 0)).trans (h1 0 ⟨le_rfl,hL⟩)
  have hpair : ∀R∈Icc (0 : Fin 2→ℝ) (fun _ => L),|f1 (R 0)*f2 (R 1)|≤C1*C2 := by
    intro R hR
    rw [abs_mul]
    exact mul_le_mul (h1 _ ⟨hR.1 0,hR.2 0⟩) (h2 _ ⟨hR.1 1,hR.2 1⟩) (abs_nonneg _) hC1
  have hp (X : G.Moduli g n (fun _ => 0)) :
      |weightedSum H T X L (fun R => f1 (R 0)*f2 (R 1))|≤
        ((K : ℝ)*(C1*C2))*simpleSum H X L (fun _ => 1) :=
    hK g n X (B.regularity g n hs X) _ _ hpair
  have hc := (hNs g hgs n L hL (fun _ => (1 : ℝ)) measurable_const 1 (by intro _ _;norm_num)).1
  have hi : Integrable (fun X : G.Moduli g n (fun _ => 0) =>
      weightedSum H T X L (fun R => f1 (R 0)*f2 (R 1))) (wpProbability G g n) := by
    apply Integrable.mono' (hc.const_mul ((K : ℝ)*(C1*C2)))
      (hNm g hgm n L hL f1 f2 hf1 hf2 C1 C2 h1 h2)
    exact Eventually.of_forall fun X => by rw [Real.norm_eq_abs];exact hp X
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫X : G.Moduli g n (fun _ => 0),((K : ℝ)*(C1*C2))*simpleSum H X L (fun _ => 1) ∂wpProbability G g n :=
      integral_mono hi.abs (hc.const_mul _) hp
    _ = _ := integral_const_mul _ _

end WP.V5.Stage1.IntersectingPairs
