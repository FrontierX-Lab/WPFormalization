import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingOriginalCatalogueLimit
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingSimplePrefix
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingFrechetLaw

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w uT

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory Asymptotics WP.Probability WP.RandomGeometry WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.External.ShortIntrinsicCompletionGeometry WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.CoreSL
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CutNeighborhood WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Spectral WP.V5.Spectral.NativeFullAssembly WP.V5.Spectral.ActualMeanCorrection
open WP.V5.Spectral.CriticalCountProof WP.V5.Spectral.CriticalMeanProof WP.V5.Spectral.CriticalMeanSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.GoodPantsLowerCount WP.V5.Critical.DisjointPants
open WP.V5.Stage1.ActualPointProcessMatching
open WP.V5.Spectral.HeckeScalarProof
open scoped UpperHalfPlane ENNReal NNReal _root_.Topology

/-- The Fréchet gap law uses the same source's vague process law and closed
upper-tail means. -/
theorem actual_moving_frechet_of_vague_and_tail_means
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {hc₀ : CompleteAmbient A} {B : SourceBundle A hc₀} {W : ClassicalWPSource B}
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG) (n : ℕ → ℕ)
    (hPos : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (hLaw : LawConverges (fun g => wpProbability G g (n g))
      (fun g => movingSourceDeficitPoint hG Q g (n g)) movingEdgePoissonLaw id ∧
      ∀ a : ℝ, 0<a → Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _=>0),
        (movingSourceDeficitPoint hG Q g (n g) X).toMeasure {x : EdgeDeficit | a≤x.val}
        ∂wpProbability G g (n g)) atTop (𝓝 (ENNReal.ofReal (edgeIntensityConstant/a)))) :
    LawConverges (fun g => wpProbability G g (n g))
      (fun g X => (1/4-sourceActualGap W hG g (n g) X)/(cuspScale g (n g))^2)
      (movingEdgeFrechetLaw : Measure ℝ) id := by
  apply wp_moving_actual_gap_frechet_law_of_cdf hG Q n hPos
  intro a ha
  apply wp_moving_actual_gap_frechet_cdf_of_voids hG n ?_ a ha
  intro x hx
  have hJoint := wp_actual_moving_edge_joint_closed_tail_counts hG Q n hLaw
    1 (fun _ => x) (fun _ => hx)
  have hVoid := wp_actual_moving_edge_lower_tail_probability hG Q n hPos 1 x hx hJoint
  simp only [Nat.lt_one_iff, Finset.sum_range_one, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, mul_one] at hVoid
  have hReal := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hVoid
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hReal
  rw [neg_div]
  apply hReal.congr'
  filter_upwards [actual_moving_prefix_void_event_eq_gap_defect hG Q n hPos x hx] with g hg
  exact congrArg (fun E => (wpProbability G g (n g)).real E) hg

/-- The original simultaneous closed tails, Fréchet gap law and simple
fixed initial ranks are consequences of the same actual WP point process,
with the geometric catalogue and its discards proved. -/
theorem wp_moving_actual_closed_tails_frechet_and_simple_of_original_catalogue
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (T : MulticurveTopology.{u,v,w,uT} G H) (AC : AmbientCurveCompatibility A.ambient T)
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain)
    (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S) (b : HuangBump)
    (FS : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (n : ℕ → ℕ)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop) :
    (∀ (d : ℕ) (a : Fin d → ℝ), (∀ i, 0 < a i) →
      LawConverges (fun g => wpProbability G g (n g))
        (fun g X i => (movingSourceDeficitPoint hG Q g (n g) X).toMeasure {x : EdgeDeficit | a i≤x.val})
        movingEdgePoissonLaw (fun (ξ : PointMeasure EdgeDeficit) i => ξ.toMeasure {x : EdgeDeficit | a i≤x.val})) ∧
    LawConverges (fun g => wpProbability G g (n g))
      (fun g X => (1/4-sourceActualGap W hG g (n g) X)/(cuspScale g (n g))^2)
      (movingEdgeFrechetLaw : Measure ℝ) id ∧
    ∀ j : ℕ, Tendsto (fun g => (wpProbability G g (n g)).real
      {X | ¬ MovingSimplePrefix j (movingSourceDeficitPoint hG Q g (n g) X)}) atTop (𝓝 0) := by
  have hLaw := wp_moving_actual_vague_and_tail_means_of_original_catalogue A B W D T AC Cuts RG MI FF
    hs03 hG Q S R b FS BG J PC n hc hclog
  have hPos := (original_moving_log_waist_regime n hc hclog).1
  exact ⟨wp_actual_moving_edge_joint_closed_tail_counts hG Q n hLaw,
    actual_moving_frechet_of_vague_and_tail_means hG Q n hPos hLaw,
    wp_actual_moving_simple_prefix_probability hG Q n hPos hLaw⟩

end WP.V5.Stage1.LiteralCutTransplant
