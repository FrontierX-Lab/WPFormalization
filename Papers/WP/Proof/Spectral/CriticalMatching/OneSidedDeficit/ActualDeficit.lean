import Papers.WP.Proof.Spectral.CriticalMatching.OneSidedDeficit.IndicatorBudget
import Papers.WP.Proof.Spectral.CriticalMatching.LocalizedLowerCount.Whole
import Papers.WP.Proof.Spectral.CriticalMatching.ActualTruncatedCount

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w
namespace WP.V5.Stage1.ActualSpectralDeficit
open Set MeasureTheory WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.CriticalMatching
open scoped ENNReal
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
  {B:SourceBundle A hc}(W:ClassicalWPSource B)(hGraph:SourceGraphCertificates W)
  (R:SpectralClassicalRegularity W hGraph)

/-- Literal coupled deficit of the physical beta-waist count and the SAME
actual positive closed-Laplacian spectrum. No artificial eigenvalue function,
point-process law or desired matching assumption occurs in the definition. -/
def sourceCountDeficit (g n:ℕ)(t:ℝ)(X:G.Moduli g n (fun _=>0)) : ENNReal :=
  (pantsEnergyCount H X t:ENNReal)-sourcePositiveCount W hGraph R g n t X

lemma sourceCountDeficit_le_count (g n:ℕ)(t:ℝ)(X:G.Moduli g n (fun _=>0)) :
    sourceCountDeficit W hGraph R g n t X ≤ (pantsEnergyCount H X t:ENNReal) :=
  tsub_le_self

lemma sourceCountDeficit_measurable (g n:ℕ)(t:ℝ)(ht:0 < t)(ht4:t < 1/4) :
    Measurable (sourceCountDeficit W hGraph R g n t) :=
  ((measurable_of_countable (fun k:ℕ=>(k:ENNReal))).comp
    (pantsEnergyCount_measurable H t ht ht4)).sub
      (sourcePositiveCount_measurable W hGraph R g n t)

/-- Finite-area spectral finiteness is proved for the fixed operator; no
infinity.toReal convention identifies a missing count with zero. -/
lemma sourcePositiveCount_ne_top (g n:ℕ)(t:ℝ)(X:G.Moduli g n (fun _=>0)) :
    sourcePositiveCount W hGraph R g n t X ≠ ⊤ := by
  by_cases hs:WP.Stable g n
  · rw [sourcePositiveCount_of_stable W hGraph R g n hs t X]
    change ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X)
      {e | e.val ≤ t} ≠ ⊤
    exact (actualLowMeasure_window_lt_top _ _ t).ne
  · delta sourcePositiveCount
    rw [dite_eq_right hs]
    exact ENNReal.zero_ne_top

/-- Exact positive-part semantics, with the original count's finiteness
established above. This is the one-sided term in the signed L1 identity. -/
lemma sourceCountDeficit_eq_real_positive_part (g n:ℕ)(t:ℝ)(X:G.Moduli g n (fun _=>0)) :
    sourceCountDeficit W hGraph R g n t X =
      ENNReal.ofReal (max ((pantsEnergyCount H X t:ℝ)-
        (sourcePositiveCount W hGraph R g n t X).toReal) 0) := by
  delta sourceCountDeficit
  rw [ENNReal.ofReal_max,ENNReal.ofReal_zero,max_eq_left (by exact bot_le),
    ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
    ENNReal.ofReal_natCast,ENNReal.ofReal_toReal (sourcePositiveCount_ne_top W hGraph R g n t X)]

end WP.V5.Stage1.ActualSpectralDeficit
