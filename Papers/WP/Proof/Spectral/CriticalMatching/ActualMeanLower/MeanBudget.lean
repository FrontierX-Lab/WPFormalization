import Papers.WP.Proof.Spectral.CriticalMatching.OneSidedDeficit.ActualDeficit
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w
namespace WP.V5.Stage1.ActualMeanLower
open Set MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.ActualSpectralDeficit
open scoped ENNReal
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
  {B:SourceBundle A hc}(W:ClassicalWPSource B)(hGraph:SourceGraphCertificates W)
  (R:SpectralClassicalRegularity W hGraph)

/-- The literal model mean is bounded by the actual spectral mean plus the
already-defined honest deficit. No integrability or count law is assumed. -/
theorem model_mean_le_actual_mean_add_deficit (g n:ℕ)(t:ℝ) :
    (∫⁻X:G.Moduli g n (fun _=>0),(pantsEnergyCount H X t:ENNReal) ∂wpProbability G g n) ≤
      (∫⁻X,sourcePositiveCount W hGraph R g n t X ∂wpProbability G g n)+
      ∫⁻X,sourceCountDeficit W hGraph R g n t X ∂wpProbability G g n := by
  calc
    _ ≤ ∫⁻X,sourcePositiveCount W hGraph R g n t X+
        sourceCountDeficit W hGraph R g n t X ∂wpProbability G g n := by
      apply lintegral_mono
      intro X
      exact le_add_tsub
    _ = _:=lintegral_add_left (sourcePositiveCount_measurable W hGraph R g n t) _

/-- The exact signed identity on the SAME actual finite counts. Integrability
is an ordinary finite-mean condition, not a desired mean or asymptotic field. -/
theorem actual_count_signed_L1_identity (g n:ℕ)(t:ℝ)
    (hN:Integrable (fun X:G.Moduli g n (fun _=>0)=>
      (sourcePositiveCount W hGraph R g n t X).toReal) (wpProbability G g n))
    (hZ:Integrable (fun X:G.Moduli g n (fun _=>0)=>(pantsEnergyCount H X t:ℝ))
      (wpProbability G g n)) :
    (∫X:G.Moduli g n (fun _=>0),
      |(sourcePositiveCount W hGraph R g n t X).toReal-(pantsEnergyCount H X t:ℝ)|
      ∂wpProbability G g n) =
      (∫X,(sourcePositiveCount W hGraph R g n t X).toReal ∂wpProbability G g n)-
      (∫X,(pantsEnergyCount H X t:ℝ) ∂wpProbability G g n)+
      2*(∫X,(sourceCountDeficit W hGraph R g n t X).toReal ∂wpProbability G g n) := by
  have heq (X:G.Moduli g n (fun _=>0)) :
      (sourceCountDeficit W hGraph R g n t X).toReal =
        max ((pantsEnergyCount H X t:ℝ)-(sourcePositiveCount W hGraph R g n t X).toReal) 0 := by
    rw [sourceCountDeficit_eq_real_positive_part W hGraph R g n t X,
      ENNReal.toReal_ofReal (le_max_right _ _)]
  have hi:Integrable (fun X:G.Moduli g n (fun _=>0)=>
      (sourceCountDeficit W hGraph R g n t X).toReal) (wpProbability G g n) := by
    have hh:Integrable (fun X=>max ((pantsEnergyCount H X t:ℝ)-
        (sourcePositiveCount W hGraph R g n t X).toReal) 0) (wpProbability G g n):=
      (hZ.sub hN).pos_part
    exact hh.congr (Filter.Eventually.of_forall (fun X=>(heq X).symm))
  have hp (X:G.Moduli g n (fun _=>0)) :
      |(sourcePositiveCount W hGraph R g n t X).toReal-(pantsEnergyCount H X t:ℝ)| =
      (sourcePositiveCount W hGraph R g n t X).toReal-(pantsEnergyCount H X t:ℝ)+
      2*(sourceCountDeficit W hGraph R g n t X).toReal := by
    rw [heq]
    by_cases h:(sourcePositiveCount W hGraph R g n t X).toReal ≤ (pantsEnergyCount H X t:ℝ)
    · rw [abs_of_nonpos (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h)),max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
      ring
  calc
    _ = ∫X,((sourcePositiveCount W hGraph R g n t X).toReal-(pantsEnergyCount H X t:ℝ))+
        2*(sourceCountDeficit W hGraph R g n t X).toReal ∂wpProbability G g n :=
      integral_congr_ae (Filter.Eventually.of_forall hp)
    _ = (∫X,(sourcePositiveCount W hGraph R g n t X).toReal-(pantsEnergyCount H X t:ℝ)
        ∂wpProbability G g n)+∫X,2*(sourceCountDeficit W hGraph R g n t X).toReal
          ∂wpProbability G g n :=
      integral_add (f:=fun X=>(sourcePositiveCount W hGraph R g n t X).toReal-
        (pantsEnergyCount H X t:ℝ)) (g:=fun X=>2*(sourceCountDeficit W hGraph R g n t X).toReal)
        (hN.sub hZ) (hi.const_mul 2)
    _ = _:=by rw [integral_sub hN hZ,integral_const_mul]

end WP.V5.Stage1.ActualMeanLower
