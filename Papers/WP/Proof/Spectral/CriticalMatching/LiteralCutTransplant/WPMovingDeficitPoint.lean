import Papers.WP.Proof.Spectral.Hecke.Scalar.MovingEdgeIntensity
import Papers.WP.Proof.Spectral.V5NumericalDefinitions
import Papers.WP.Proof.Spectral.CriticalMatching.ActualPointProcessMatching.ActualPoints
import Papers.WP.Proof.Probability.PointMeasureDilation

/-! The original moving spectral point process on the positive deficit
carrier, constructed by the proper affine map of the actual spectral graph. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w

namespace WP.V5.Stage1.LiteralCutTransplant

open Set _root_.Topology MeasureTheory WP.External WP.External.HyperbolicPacking WP.Probability
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.ActualPointProcessMatching WP.V5.Stage1.LocalizedLowerCount
open WP.V5.Spectral.HeckeScalarProof
open scoped ENNReal _root_.Topology CompactlySupported

/-- The literal change of variables in the point measure of Theorem 16.1. -/
def movingDeficitOfEnergy (c : ℝ) (hc : 0 < c) (e : ActualOperator.LowEnergy) : EdgeDeficit :=
  ⟨(1/4-e.val)/c^2,div_pos (sub_pos.mpr e.property.2) (sq_pos_of_pos hc)⟩

private theorem movingDeficitOfEnergy_continuous (c : ℝ) (hc : 0 < c) : Continuous (movingDeficitOfEnergy c hc) := by
  apply Continuous.subtype_mk
  exact (continuous_const.sub continuous_subtype_val).div_const _

private theorem movingDeficitOfEnergy_closed_embedding (c : ℝ) (hc : 0 < c) :
    IsClosedEmbedding (movingDeficitOfEnergy c hc) := by
  have hc₂ := sq_pos_of_pos hc
  let g (x : EdgeDeficit) : ℝ := 1/4-x.val*c^2
  have hG : Continuous g := continuous_const.sub (continuous_subtype_val.mul continuous_const)
  have hComp : g ∘ movingDeficitOfEnergy c hc = (Subtype.val : ActualOperator.LowEnergy → ℝ) := by
    funext e
    change 1/4-((1/4-e.val)/c^2)*c^2=e.val
    rw [div_mul_cancel₀ _ hc₂.ne']
    ring
  have hRange : range (movingDeficitOfEnergy c hc) = {x : EdgeDeficit | x.val ≤ 1/4/c^2} := by
    ext x
    constructor
    · rintro ⟨e,rfl⟩
      exact div_le_div_of_nonneg_right (sub_le_self _ e.property.1) hc₂.le
    · intro hx
      have hx' : x.val*c^2 ≤ 1/4 := (le_div_iff₀ hc₂).mp hx
      have hp : 0 < x.val*c^2 := mul_pos x.property hc₂
      refine ⟨⟨g x,sub_nonneg.mpr hx',sub_lt_self _ hp⟩,?_⟩
      apply Subtype.ext
      change (1/4-(1/4-x.val*c^2))/c^2=x.val
      rw [show 1/4-(1/4-x.val*c^2) = x.val*c^2 by ring,mul_div_cancel_right₀ _ hc₂.ne']
  exact ⟨IsEmbedding.of_comp (movingDeficitOfEnergy_continuous c hc) hG
    (hComp.symm ▸ IsEmbedding.subtypeVal),hRange.symm ▸ isClosed_le continuous_subtype_val continuous_const⟩

private theorem movingDeficitPushforward_locally_finite (c : ℝ) (hc : 0 < c) (ξ : PointMeasure ActualOperator.LowEnergy) :
    IsLocallyFiniteMeasure (ξ.toMeasure.map (movingDeficitOfEnergy c hc)) := by
  have h := movingDeficitOfEnergy_closed_embedding c hc
  let : IsFiniteMeasureOnCompacts (ξ.toMeasure.map (movingDeficitOfEnergy c hc)) := ⟨by
    intro K hK
    rw [h.measurableEmbedding.map_apply]
    exact (h.isCompact_preimage hK).measure_lt_top⟩
  exact isLocallyFiniteMeasure_of_isFiniteMeasureOnCompacts

/-- Original finite multiplicities are preserved by a proved proper map,
so the literal affine pushforward is a genuine Radon point measure. -/
def movingDeficitPushforward (c : ℝ) (hc : 0 < c) (ξ : PointMeasure ActualOperator.LowEnergy) : PointMeasure EdgeDeficit where
  toMeasure := ξ.toMeasure.map (movingDeficitOfEnergy c hc)
  locallyFinite := movingDeficitPushforward_locally_finite c hc ξ
  regular := by
    let := movingDeficitPushforward_locally_finite c hc ξ
    infer_instance
  integerOnRelCompact := by
    intro B hB hK
    have h := movingDeficitOfEnergy_closed_embedding c hc
    rw [h.measurableEmbedding.map_apply]
    exact ξ.integerOnRelCompact _ (hB.preimage h.measurableEmbedding.measurable)
      ((h.isCompact_preimage hK).closure_of_subset (preimage_mono subset_closure))

private theorem movingDeficitPushforward_continuous (c : ℝ) (hc : 0 < c) : Continuous (movingDeficitPushforward c hc) := by
  let f : CocompactMap ActualOperator.LowEnergy EdgeDeficit :=
    ⟨⟨movingDeficitOfEnergy c hc,movingDeficitOfEnergy_continuous c hc⟩,(movingDeficitOfEnergy_closed_embedding c hc).tendsto_cocompact⟩
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro ψ
  have he (ξ : PointMeasure ActualOperator.LowEnergy) :
      (∫ x, ψ x ∂(movingDeficitPushforward c hc ξ).toMeasure) = ∫ x, ψ.comp f x ∂ξ.toMeasure :=
    integral_map (movingDeficitOfEnergy_continuous c hc).measurable.aemeasurable ψ.continuous.aestronglyMeasurable
  simpa only [Function.comp_def,he] using pointMeasure_vague_test_continuous (ψ.comp f)

/-- The proper affine spectral pushforward is measurable in the vague Borel spaces. -/
theorem movingDeficitPushforward_measurable (c : ℝ) (hc : 0 < c) :
    Measurable (movingDeficitPushforward c hc) :=
  (movingDeficitPushforward_continuous c hc).measurable

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc₀ : CompleteAmbient A} {B : SourceBundle A hc₀} {W : ClassicalWPSource B}

/-- The actual `D_X` of Theorem 16.1 on the original spectral source. -/
def movingSourceDeficitPoint (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (g n : ℕ) : G.Moduli g n (fun _=>0) → PointMeasure EdgeDeficit :=
  if h : 0 < cuspScale g n then
    movingDeficitPushforward (cuspScale g n) h ∘ sourceActualPoint W hG Q g n
  else fun _ => emptyPointMeasure

theorem movingSourceDeficitPoint_measurable (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (g n : ℕ) : Measurable (movingSourceDeficitPoint hG Q g n) := by
  by_cases h : 0 < cuspScale g n
  · rw [movingSourceDeficitPoint,dite_eq_left h]
    exact (movingDeficitPushforward_continuous _ h).measurable.comp (sourceActualPoint_measurable W hG Q g n)
  · rw [movingSourceDeficitPoint,dite_eq_right h]
    exact measurable_const

/-- The upper tail of the genuine moved point measure is the same WP
spectral count already used in (K.5) and (K.19). -/
theorem movingSourceDeficitPoint_upper_tail (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (g n : ℕ) (hs : WP.Stable g n) (hc : 0 < cuspScale g n) (a : ℝ) (X : G.Moduli g n (fun _=>0)) :
    (movingSourceDeficitPoint hG Q g n X).toMeasure {x : EdgeDeficit | a ≤ x.val} =
      sourcePositiveCount W hG Q g n (1/4-a*(cuspScale g n)^2) X := by
  rw [movingSourceDeficitPoint,dite_eq_left hc,sourcePositiveCount_of_stable W hG Q g n hs]
  simp only [Function.comp_apply,movingDeficitPushforward,sourceActualPoint_of_stable W hG Q g n hs]
  rw [(movingDeficitOfEnergy_closed_embedding _ hc).measurableEmbedding.map_apply]
  congr 1
  ext e
  simp only [mem_preimage,mem_ofPred_eq,movingDeficitOfEnergy,le_div_iff₀ (sq_pos_of_pos hc)]
  constructor <;> intro h <;> linarith

end WP.V5.Stage1.LiteralCutTransplant
