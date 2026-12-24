import Papers.WP.Proof.RandomGeometry.V5BCNative.SourceTail.ChildCone
import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineSource.FiniteCylinders

/-! Fixed deterministic-index Markov disintegration of the SAME complete BC
trajectory. The initial angle is external and every stored side tree remains
in the prefix/future. This is not a one-step stopping-time assertion. -/
noncomputable section
namespace WP.V5.Brownian.BC.FixedCutProduct
open Common Common.Followup RootCone SourceTail MeasureTheory ProbabilityTheory Set
open WP.V5.Brownian.TerminalDictionary SourceConstruction
open scoped ENNReal ProbabilityTheory

def shiftBy (n : ℕ) (ω : Trajectory) : Trajectory := fun k => ω (k+n)

lemma measurable_shiftBy (n : ℕ) : Measurable (shiftBy n) := by
  apply Measurable.of_eval
  intro k
  exact measurable_pi_apply (k+n)

def splitAt (h : ℕ) (ω : Trajectory) : PrefixData h × Trajectory :=
  (takePrefix h ω,shiftBy h ω)

lemma measurable_splitAt (h : ℕ) : Measurable (splitAt h) :=
  (Common.measurable_takePrefix h).prodMk (measurable_shiftBy h)

def prefixTailKernel (S : SourceFamily) (h : ℕ) : Kernel (PrefixData (h+1)) Trajectory :=
  (continuationKernel S).comap (fun p => p (Fin.last h)) (measurable_pi_apply _)

instance prefixTailKernel_markov (S : SourceFamily) (h : ℕ) :
    IsMarkovKernel (prefixTailKernel S h) := by
  unfold prefixTailKernel
  infer_instance

lemma prefixTailKernel_apply (S : SourceFamily) (h : ℕ) (p : PrefixData (h+1)) :
    prefixTailKernel S h p = continuationKernel S (p (Fin.last h)) := rfl

lemma split_cons (h : ℕ) (s : SpineStep) (ω : Trajectory) :
    splitAt (h+1) (consTrajectory s ω) =
      (Fin.cons s (takePrefix h ω),shiftBy h ω) := by
  apply Prod.ext
  · funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  · rfl

lemma measurable_tailTest (S : SourceFamily) (h : ℕ)
    (f : PrefixData (h+1) × Trajectory → ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun p => ∫⁻ ω, f (p,ω) ∂prefixTailKernel S h p) :=
  hf.lintegral_kernel_prod_right'

/-- Full finite-prefix/whole-future disintegration. The tail kernel is derived
from the original three-field Source by its literal cylinder identities. -/
theorem source_split_integral (S : SourceFamily) (h : ℕ) (θ : SpineType)
    (T : ClassicalSpineSource θ) (f : PrefixData (h+1) × Trajectory → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ ω, f (splitAt (h+1) ω) ∂sourceTrajectoryLaw θ T) =
      ∫⁻ p, ∫⁻ ω, f (p,ω) ∂prefixTailKernel S h p ∂orderedPrefixKernel (h+1) θ := by
  induction h generalizing θ with
  | zero =>
    rw [source_head_disintegration S θ T,
      Measure.lintegral_bind (f := fun ω => f (splitAt 1 ω)) (consKernel S).measurable.aemeasurable (hf.comp (measurable_splitAt 1)).aemeasurable,
      ordered_integral_one θ _ (measurable_tailTest S 0 f hf)]
    apply lintegral_congr
    intro s
    have hc : Measurable (consTrajectory s) :=
      measurable_consTrajectory.comp (measurable_const.prodMk measurable_id)
    rw [consKernel_apply,lintegral_map (f := fun ω => f (splitAt 1 ω)) (hf.comp (measurable_splitAt 1)) hc]
    apply lintegral_congr
    intro ω
    rw [split_cons]
    congr 2
    funext i
    exact Fin.cases rfl (fun j => Fin.elim0 j) i
  | succ h ih =>
    rw [source_head_disintegration S θ T,
      Measure.lintegral_bind (f := fun ω => f (splitAt (h+2) ω)) (consKernel S).measurable.aemeasurable (hf.comp (measurable_splitAt (h+2))).aemeasurable,
      ordered_integral_cons (h+1) θ _ (measurable_tailTest S (h+1) f hf)]
    apply lintegral_congr
    intro s
    have hc : Measurable (consTrajectory s) :=
      measurable_consTrajectory.comp (measurable_const.prodMk measurable_id)
    rw [consKernel_apply,lintegral_map (f := fun ω => f (splitAt (h+2) ω)) (hf.comp (measurable_splitAt (h+2))) hc]
    let fs : PrefixData (h+1) × Trajectory → ℝ≥0∞ := fun q => f (Fin.cons s q.1,q.2)
    have hfs : Measurable fs := hf.comp
      (((measurable_cons (h+1)).comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
    simp_rw [split_cons]
    change (∫⁻ ω, fs (splitAt (h+1) ω) ∂sourceTrajectoryLaw _ (S _)) = _
    rw [ih _ (S _) fs hfs]
    apply lintegral_congr
    intro p
    simp only [prefixTailKernel_apply,Fin.cons_last]
    rfl

/-- Equality of genuine raw measures; probability proofs are not embedded
inside a ProbabilityMeasure data constructor. -/
theorem source_split_joint (S : SourceFamily) (h : ℕ) (θ : SpineType)
    (T : ClassicalSpineSource θ) :
    (sourceTrajectoryLaw θ T).map (splitAt (h+1)) =
      (orderedPrefixKernel (h+1) θ) ⊗ₘ prefixTailKernel S h := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (measurable_splitAt (h+1)),Measure.lintegral_compProd hf]
  exact source_split_integral S h θ T f hf

end WP.V5.Brownian.BC.FixedCutProduct
