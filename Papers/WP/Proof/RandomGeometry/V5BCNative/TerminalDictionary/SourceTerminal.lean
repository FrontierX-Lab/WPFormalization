import Papers.WP.Proof.RandomGeometry.V5BCNative.Common.ClassicalSpine
import Papers.WP.Proof.RandomGeometry.V5BCNative.TerminalDictionary.TerminalPowers

/-! Source terminal types are the actual BC spine coordinates, rather than a
name assigned to kernel powers. Identification uses only the literal cylinders. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.TerminalDictionary
open MeasureTheory ProbabilityTheory Set
open WP.V5.Brownian.BC BC.Common SpineKernel

lemma prefix_terminal_last (h:ℕ) (θ:ℝ) (p:PrefixData (h+1)) :
    prefixTerminal θ (h+1) p=continuationType (p ⟨h,by omega⟩) := by
  induction h generalizing θ with
  | zero => rfl
  | succ h ih =>
    change prefixTerminal (continuationType (p 0)) (h+1) (fun i=>p i.succ)=_
    rw [ih]
    rfl

lemma prefix_terminal_incoming (θ:ℝ) (h:ℕ) (ω:Trajectory) :
    prefixTerminal θ h (takePrefix h ω)=incomingType θ ω h := by
  cases h with
  | zero => rfl
  | succ h => rw [prefix_terminal_last];rfl

def actualTerminalAngle (θ:SpineType) (h:ℕ) (ω:Spine θ.val) : SpineType :=
  ⟨incomingType θ.val ω.val h,by
    cases h with
    | zero => exact θ.property
    | succ h =>
      have hs:=ω.property h
      change 0≤continuationType (ω.val h) ∧ continuationType (ω.val h)<Real.pi
      exact ⟨hs.2.1.le,by linarith [hs.1,hs.2.2.2.1]⟩⟩

lemma actualTerminalAngle_val (θ:SpineType) (h:ℕ) (ω:Spine θ.val) :
    (actualTerminalAngle θ h ω).val=incomingType θ.val ω.val h := rfl

lemma measurable_actualTerminalAngle (θ:SpineType) (h:ℕ) :
    Measurable (actualTerminalAngle θ h) := by
  have hm : Measurable (fun ω:Spine θ.val=>incomingType θ.val ω.val h) := by
    cases h with
    | zero => exact measurable_const
    | succ h =>
      exact ((measurable_pi_apply h).comp measurable_subtype_coe).snd.fst.snd
  exact hm.subtype_mk

theorem source_terminal_real_map (θ:SpineType) (S:ClassicalSpineSource θ) (h:ℕ) :
    S.probability.map (fun ω=>incomingType θ.val ω.val h)=
      ((actualSpineKernel^h) θ).map (Subtype.val:SpineType→ℝ) := by
  calc
    _ = S.probability.map (fun ω=>prefixTerminal θ.val h (takePrefix h ω.val)) := by
      congr 1
      funext ω
      exact (prefix_terminal_incoming θ.val h ω.val).symm
    _ = (S.probability.map (fun ω=>takePrefix h ω.val)).map (prefixTerminal θ.val h) :=
      (Measure.map_map ((measurable_prefix_terminal h).comp
        (measurable_const.prodMk measurable_id)) (measurable_spinePrefix θ h)).symm
    _ = (prefixMeasure h θ.val).map (prefixTerminal θ.val h) := by rw [S.cylinders h]
    _ = _ := actual_prefix_terminal_map θ h

theorem source_terminal_kernel_power (θ:SpineType) (S:ClassicalSpineSource θ) (h:ℕ) :
    S.probability.map (actualTerminalAngle θ h)=(actualSpineKernel^h) θ := by
  apply (MeasurableEmbedding.subtype_coe measurableSet_Ico).map_injective
  rw [Measure.map_map measurable_subtype_coe (measurable_actualTerminalAngle θ h)]
  exact source_terminal_real_map θ S h

theorem source_exists_with_terminal_kernel_powers (θ:SpineType) :
    ∃ S:ClassicalSpineSource θ,∀ h:ℕ,
      S.probability.map (actualTerminalAngle θ h)=(actualSpineKernel^h) θ := by
  obtain ⟨S⟩:=classical_spine_source_exists θ
  exact ⟨S,source_terminal_kernel_power θ S⟩

end WP.V5.Brownian.TerminalDictionary
