import Papers.WP.Proof.Spectral.CriticalMatching.SharpCountMatching.CountEvents
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingCountProbability
import Papers.WP.Proof.Probability.LawConvergenceBadEvent
import Papers.WP.Proof.Probability.PoissonVoidProbability

/-! Finite upper-tail law transfer at the original moving thresholds in
Theorem 16.1. The model's joint law may have dependent tail coordinates. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w uX

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.Probability
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.SharpCountMatching WP.V5.Stage1.PantsEnergy
open scoped ENNReal NNReal _root_.Topology

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc₀ : CompleteAmbient A} {B : SourceBundle A hc₀} {W : ClassicalWPSource B}

/-- The genuine integer upper-tail spectral count. The finite prefix outside
positive moving scale has zero by convention. -/
def movingSourcePrefixCount (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (g n : ℕ) (a : ℝ) : G.Moduli g n (fun _ => 0) → ℕ :=
  if ht : 1/4-a*(cuspScale g n)^2 < (1/4:ℝ) then
    sourcePositiveCountNat W hG Q g n _ ht
  else fun _ => 0

private theorem movingSourcePrefixCount_measurable (hG : SourceGraphCertificates W)
    (Q : SpectralClassicalRegularity W hG) (g n : ℕ) (a : ℝ) :
    Measurable (movingSourcePrefixCount hG Q g n a) := by
  by_cases ht : 1/4-a*(cuspScale g n)^2 < (1/4:ℝ)
  · simpa only [movingSourcePrefixCount,dite_eq_left ht] using sourcePositiveCountNat_measurable W hG Q g n _ ht
  · simp only [movingSourcePrefixCount,dite_eq_right ht]
    exact measurable_const

/-- (K.19) gives equality of the actual spectral and physical model count
vectors outside events of probability tending to zero, at every prescribed
finite list of the original moving thresholds. -/
theorem wp_moving_joint_prefix_mismatch_tendsto_zero
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG) (n : ℕ → ℕ)
    (hPos : ∀ᶠ g in atTop, 0 < cuspScale g (n g)) (d : ℕ) (a : Fin d → ℝ) (ha : ∀ i, 0 < a i)
    (hIntegral : ∀ i, ∀ᶠ g in atTop, Integrable (fun X =>
      |(sourcePositiveCount W hG Q g (n g) (1/4-a i*(cuspScale g (n g))^2) X).toReal-
        (pantsEnergyCount H X (1/4-a i*(cuspScale g (n g))^2):ℝ)|) (wpProbability G g (n g)))
    (hError : ∀ i, Tendsto (fun g => ∫ X : G.Moduli g (n g) (fun _ => 0),
      |(sourcePositiveCount W hG Q g (n g) (1/4-a i*(cuspScale g (n g))^2) X).toReal-
        (pantsEnergyCount H X (1/4-a i*(cuspScale g (n g))^2):ℝ)| ∂wpProbability G g (n g)) atTop (𝓝 0)) :
    Tendsto (fun g => (wpProbability G g (n g)).real {X |
      (fun i => movingSourcePrefixCount hG Q g (n g) (a i) X) ≠
        (fun i => pantsEnergyCount H X (1/4-a i*(cuspScale g (n g))^2))}) atTop (𝓝 0) := by
  let μ (g : ℕ) := wpProbability G g (n g)
  let t (i : Fin d) (g : ℕ) := 1/4-a i*(cuspScale g (n g))^2
  let N (g : ℕ) (X : G.Moduli g (n g) (fun _=>0)) (i : Fin d) := movingSourcePrefixCount hG Q g (n g) (a i) X
  let Z (g : ℕ) (X : G.Moduli g (n g) (fun _=>0)) (i : Fin d) := pantsEnergyCount H X (t i g)
  let E (i : Fin d) (g : ℕ) := {X | N g X i ≠ Z g X i}
  have hSingle (i : Fin d) : Tendsto (fun g => (μ g).real (E i g)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_ (hError i)
    filter_upwards [hPos,hIntegral i] with g hPos hI
    let _ : IsFiniteMeasure (μ g) := WP.RandomGeometry.wpProbability_isFinite G g (n g)
    have ht : t i g < 1/4 := sub_lt_self _ (mul_pos (ha i) (sq_pos_of_pos hPos))
    have he (X : G.Moduli g (n g) (fun _=>0)) : (N g X i:ℝ) =
        (sourcePositiveCount W hG Q g (n g) (t i g) X).toReal := by
      have ht' : 1/4-a i*(cuspScale g (n g))^2 < (1/4:ℝ) := ht
      simpa only [N,movingSourcePrefixCount,dite_eq_left ht'] using sourcePositiveCountNat_real W hG Q g (n g) (t i g) ht X
    have h := nat_count_mismatch_probability_le_L1 (μ g) (fun X => N g X i) (fun X => Z g X i)
      (by simpa only [he] using hI)
    simpa only [he] using h
  have hSum : Tendsto (fun g => ∑ i : Fin d,(μ g).real (E i g)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hSingle i)
  apply squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_ hSum
  refine Eventually.of_forall fun g => ?_
  let _ : IsFiniteMeasure (μ g) := WP.RandomGeometry.wpProbability_isFinite G g (n g)
  have hSubset : {X | N g X ≠ Z g X} ⊆ ⋃ i,E i g := by
    intro X hX
    by_contra h
    apply hX
    funext i
    by_contra hi
    exact h (mem_iUnion.mpr ⟨i,hi⟩)
  exact (measureReal_mono (μ := μ g) hSubset).trans (measureReal_iUnion_fintype_le _)

/-- Joint convergence of any finite list of the actual upper-tail counts
follows from the matched moving model on this same source. -/
theorem wp_moving_joint_spectral_law_of_model_law
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG) (n : ℕ → ℕ)
    (hPos : ∀ᶠ g in atTop, 0 < cuspScale g (n g)) (d : ℕ) (a : Fin d → ℝ) (ha : ∀ i, 0 < a i)
    {Y : Type uX} [MeasurableSpace Y] (ν : Measure Y) (Υ : Y → Fin d → ℕ)
    (hModel : LawConverges (fun g => wpProbability G g (n g))
      (fun g X i => pantsEnergyCount H X (1/4-a i*(cuspScale g (n g))^2)) ν Υ)
    (hMatch : Tendsto (fun g => (wpProbability G g (n g)).real {X |
      (fun i => movingSourcePrefixCount hG Q g (n g) (a i) X) ≠
        (fun i => pantsEnergyCount H X (1/4-a i*(cuspScale g (n g))^2))}) atTop (𝓝 0)) :
    LawConverges (fun g => wpProbability G g (n g))
      (fun g X i => movingSourcePrefixCount hG Q g (n g) (a i) X) ν Υ := by
  let μ (g : ℕ) := wpProbability G g (n g)
  let t (i : Fin d) (g : ℕ) := 1/4-a i*(cuspScale g (n g))^2
  let N (g : ℕ) (X : G.Moduli g (n g) (fun _=>0)) (i : Fin d) := movingSourcePrefixCount hG Q g (n g) (a i) X
  let Z (g : ℕ) (X : G.Moduli g (n g) (fun _=>0)) (i : Fin d) := pantsEnergyCount H X (t i g)
  let E (g : ℕ) := {X | N g X ≠ Z g X}
  have hNZ (g : ℕ) : Measurable (N g) := Measurable.of_eval fun i => movingSourcePrefixCount_measurable hG Q g (n g) (a i)
  have hZZ : ∀ᶠ g in atTop, Measurable (Z g) := by
    filter_upwards [hPos] with g hg
    exact Measurable.of_eval (fun i => pantsEnergyCount_measurable_below_quarter H (t i g)
      (sub_lt_self _ (mul_pos (ha i) (sq_pos_of_pos hg))))
  have hp : ∀ᶠ g in atTop, IsProbabilityMeasure (μ g) := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with g hg
    have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
    exact wpProbability_isProbabilityMeasure G g (n g) hs (Q.uniformRegularity.1 g (n g) hs)
  refine lawConverges_of_eq_off_bad_events μ N Z ν Υ hp (Eventually.of_forall fun g => (hNZ g).aemeasurable)
    (hZZ.mono fun _ h => h.aemeasurable) E ?_ (Eventually.of_forall fun _ _ h => not_not.mp h) hMatch hModel
  filter_upwards [hZZ] with g hg
  exact (measurableSet_eq_fun (hNZ g) hg).compl

/-- The spectral upper-tail void at one threshold has the original
Fréchet value once the single model count law and exact matching hold. -/
theorem wp_moving_spectral_void_probability_of_model_law
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG) (n : ℕ → ℕ)
    (hPos : ∀ᶠ g in atTop, 0 < cuspScale g (n g)) (a : ℝ) (ha : 0 < a)
    (hModel : LawConverges (fun g => wpProbability G g (n g))
      (fun g X (_ : Fin 1) => pantsEnergyCount H X (1/4-a*(cuspScale g (n g))^2))
      (productPoissonMeasure (fun _ => Real.toNNReal (edgeIntensityConstant/a))) (fun z => z))
    (hMatch : Tendsto (fun g => (wpProbability G g (n g)).real {X |
      movingSourcePrefixCount hG Q g (n g) a X ≠ pantsEnergyCount H X (1/4-a*(cuspScale g (n g))^2)})
      atTop (𝓝 0)) :
    Tendsto (fun g => (wpProbability G g (n g)).real {X | movingSourcePrefixCount hG Q g (n g) a X = 0})
      atTop (𝓝 (Real.exp (-edgeIntensityConstant/a))) := by
  have h (g : ℕ) : {X : G.Moduli g (n g) (fun _=>0) |
      (fun _ : Fin 1 => movingSourcePrefixCount hG Q g (n g) a X) ≠
        (fun _ => pantsEnergyCount H X (1/4-a*(cuspScale g (n g))^2))} =
      {X | movingSourcePrefixCount hG Q g (n g) a X ≠ pantsEnergyCount H X (1/4-a*(cuspScale g (n g))^2)} := by
    ext X
    simp only [mem_ofPred_eq]
    exact not_congr ⟨fun he => congrFun he 0,fun he => funext fun _ => he⟩
  have hLaw := wp_moving_joint_spectral_law_of_model_law hG Q n hPos 1 (fun _ => a) (fun _ => ha)
    (productPoissonMeasure (fun _ => Real.toNNReal (edgeIntensityConstant/a))) (fun z => z) hModel
    (by simpa only [h] using hMatch)
  have hκ : 0 ≤ edgeIntensityConstant/a := by unfold edgeIntensityConstant; positivity
  simpa only [Real.coe_toNNReal _ hκ,neg_div] using
    poisson_void_probability_tendsto (fun g => wpProbability G g (n g))
      (fun g X (_ : Fin 1) => movingSourcePrefixCount hG Q g (n g) a X)
      (fun _ => Real.toNNReal (edgeIntensityConstant/a))
      (Eventually.of_forall fun g => Measurable.of_eval fun _ => movingSourcePrefixCount_measurable hG Q g (n g) a)
      hLaw (0 : Fin 1)

end WP.V5.Stage1.LiteralCutTransplant
