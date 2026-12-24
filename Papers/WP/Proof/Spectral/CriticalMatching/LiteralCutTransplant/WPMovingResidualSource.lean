import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingResidualDeficitPoint
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.ResidualVagueTransfer
import Papers.WP.Proof.Probability.PointMeasureAtoms

/-! The exact joint point law and tail means of the actual residual and
cuspidal moving spectra of the same WP surface. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory WP.Probability WP.RandomGeometry
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Spectral.HeckeScalarProof
open WP.V5.Stage1.ActualCuspidalExclusion WP.V5.Stage1.SharpCountMatching
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open scoped ENNReal _root_.Topology

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc₀ : CompleteAmbient A} {B : SourceBundle A hc₀} {W : ClassicalWPSource B}
  (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)

/-- Corollary 16.2's joint vague law and both tail means, on the literal
same-operator positive discrete spectrum. The total law and mean are the
conclusions of Theorem 16.1. Cuspidal exhaustion is supplied by K.4. -/
theorem wp_moving_residual_cuspidal_law_and_tail_means
    (n : ℕ→ℕ) (hp : ∀ᶠ g in atTop,0 < cuspScale g (n g))
    (hLaw : LawConverges (fun g=>wpProbability G g (n g))
      (fun g=>movingSourceDeficitPoint hG Q g (n g)) movingEdgePoissonLaw id)
    (hMean : ∀ a>0,Tendsto (fun g=>∫⁻ X,
      (movingSourceDeficitPoint hG Q g (n g) X).toMeasure {x : EdgeDeficit | a≤x.val}
      ∂wpProbability G g (n g)) atTop (𝓝 (ENNReal.ofReal (edgeIntensityConstant/a))))
    (hCusp : ∀ a>0,
      Tendsto (fun g=>wpProbability G g (n g)
        {X|sourceCuspWindow W hG g (n g) (1/4-a*(cuspScale g (n g))^2) X≠0}) atTop (𝓝 0) ∧
      Tendsto (fun g=>∫⁻ X,sourceCuspWindow W hG g (n g) (1/4-a*(cuspScale g (n g))^2) X
        ∂wpProbability G g (n g)) atTop (𝓝 0)) :
    LawConverges (fun g=>wpProbability G g (n g))
      (fun g X=>(movingSourceResidualDeficitPoint hG Q g (n g) X,
        movingSourceCuspidalDeficitPoint hG Q g (n g) X)) movingEdgePoissonLaw (fun ξ=>(ξ,emptyPointMeasure)) ∧
    ∀ a>0,
      Tendsto (fun g=>∫⁻ X,(movingSourceResidualDeficitPoint hG Q g (n g) X).toMeasure
        {x : EdgeDeficit | a≤x.val} ∂wpProbability G g (n g)) atTop
        (𝓝 (ENNReal.ofReal (edgeIntensityConstant/a))) ∧
      Tendsto (fun g=>∫⁻ X,(movingSourceCuspidalDeficitPoint hG Q g (n g) X).toMeasure
        {x : EdgeDeficit | a≤x.val} ∂wpProbability G g (n g)) atTop (𝓝 0) := by
  let μ (g : ℕ) := wpProbability G g (n g)
  let T := fun g=>movingSourceDeficitPoint hG Q g (n g)
  let R := fun g=>movingSourceResidualDeficitPoint hG Q g (n g)
  let C := fun g=>movingSourceCuspidalDeficitPoint hG Q g (n g)
  have hprob : ∀ᶠ g in atTop,IsProbabilityMeasure (μ g) := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with g hg
    have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
    exact wpProbability_isProbabilityMeasure G g (n g) hs (Q.uniformRegularity.1 g (n g) hs)
  have hBad (a : ℝ) (ha : 0<a) :
      Tendsto (fun g=>μ g {X|(C g X).toMeasure {x : EdgeDeficit | a≤x.val}≠0}) atTop (𝓝 0) := by
    apply (hCusp a ha).1.congr'
    filter_upwards [hp] with g hg
    congr 1
    ext X
    simp only [mem_ofPred_eq,C,movingSourceCuspidalDeficitPoint_upper_tail hG Q g (n g) hg a ha]
  refine ⟨moving_edge_joint_residual_cuspidal_law μ T R C hprob
    (fun g=>movingSourceDeficitPoint_measurable hG Q g (n g))
    (fun g=>movingSourceResidualDeficitPoint_measurable hG Q g (n g))
    (fun g=>movingSourceCuspidalDeficitPoint_measurable hG Q g (n g))
    (fun g=>movingSourceDeficitPoint_measure_split hG Q g (n g)) hBad movingEdgePoissonLaw hLaw,?_⟩
  intro a ha
  let S := {x : EdgeDeficit | a≤x.val}
  have hC : Tendsto (fun g=>∫⁻ X,(C g X).toMeasure S ∂μ g) atTop (𝓝 0) := by
    apply (hCusp a ha).2.congr'
    filter_upwards [hp] with g hg
    exact lintegral_congr (fun X=>(movingSourceCuspidalDeficitPoint_upper_tail hG Q g (n g) hg a ha X).symm)
  refine ⟨?_,hC⟩
  have hS : MeasurableSet S := measurableSet_le measurable_const measurable_subtype_coe
  have hMeasR (g : ℕ) : Measurable (fun X=>(R g X).toMeasure S) :=
    (pointMeasure_borel_eval_measurable hS).comp (movingSourceResidualDeficitPoint_measurable hG Q g (n g))
  have hEq (g : ℕ) :
      (∫⁻ X,(T g X).toMeasure S ∂μ g) = (∫⁻ X,(R g X).toMeasure S ∂μ g)+(∫⁻ X,(C g X).toMeasure S ∂μ g) := by
    rw [←lintegral_add_left (hMeasR g)]
    apply lintegral_congr
    intro X
    dsimp only [T]
    rw [movingSourceDeficitPoint_measure_split,Measure.add_apply]
  have hF := ENNReal.tendsto_sub (a:=ENNReal.ofReal (edgeIntensityConstant/a)) (b:=0) (Or.inr ENNReal.zero_ne_top)
  refine (by simpa only [Function.comp_def,tsub_zero] using hF.comp ((hMean a ha).prodMk_nhds hC) :
    Tendsto (fun g=>(∫⁻ X,(T g X).toMeasure S ∂μ g)-(∫⁻ X,(C g X).toMeasure S ∂μ g)) atTop
      (𝓝 (ENNReal.ofReal (edgeIntensityConstant/a)))).congr' ?_
  filter_upwards [hC.eventually_lt_const (show (0:ℝ≥0∞)<⊤ from ENNReal.zero_lt_top)] with g hg
  rw [hEq,ENNReal.add_sub_cancel_right hg.ne]

end WP.V5.Stage1.LiteralCutTransplant
