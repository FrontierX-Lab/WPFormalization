import Papers.WP.Proof.RandomGeometry.V5BCNative.RawRootDecorationTV.RemainingSize
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Passing from the genuine fixed-size half-type tree to the child selected
in the original conditioned root forest. The cemetery branch may take any
fixed value. No independence of the selected port and the tree is assumed. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace WP.V5.Brownian.BC.SelectedChildJoint
open Common VertexRoot StarFactor NativeLawClosure ChildLaw

theorem recorded_prob (k : ℕ) : IsProbabilityMeasure (recordedJointLaw (k + 2)) := by
  have hm : Measurable (Sum.map (id : Unit → Unit)
      (Prod.fst : CompleteDecoration × FiniteTree → _)) := measurable_id.sumMap measurable_fst
  apply (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mp
  rw [actual_recordedJointLaw_forget]
  exact native_finiteCompleteLaw_probability _ (by omega)

/-- On the live event the selected child has more than half the total size. -/
def largeSide (n : ℕ) : Set CompleteDecoration := {d | n / 2 < n - completeSideMass d}

theorem measurable_largeSide (n : ℕ) : MeasurableSet (largeSide n) :=
  measurableSet_lt measurable_const (measurable_const.sub measurable_completeSideMass)

def liveMark (n : ℕ) : Set JointCemetery :=
  Sum.inr '' ((Prod.fst : CompleteDecoration × FiniteTree → _) ⁻¹' largeSide n)

theorem measurable_liveMark (n : ℕ) : MeasurableSet (liveMark n) :=
  ((measurable_largeSide n).preimage measurable_fst).inr_image

variable {X : Type*} [MeasurableSpace X]

def markedRead (F : FiniteTree → X) (x : X) : JointCemetery → X :=
  Sum.elim (fun _ => x) (fun p => F p.2)

theorem measurable_markedRead {F : FiniteTree → X} (hF : Measurable F) (x : X) :
    Measurable (markedRead F x) :=
  measurable_const.sumElim (hF.comp measurable_snd)

theorem markedRead_lower (n : ℕ) {F : FiniteTree → X} (hF : Measurable F)
    (x : X) {G : Set X} (hG : MeasurableSet G) (b : ℝ≥0∞)
    (h : ∀ m : ℕ, n / 2 < m → b ≤ conditionedChild m (F ⁻¹' G)) :
    b * recordedJointLaw n (liveMark n) ≤ recordedJointLaw n (markedRead F x ⁻¹' G) := by
  let S := (Prod.fst : CompleteDecoration × FiniteTree → _) ⁻¹' largeSide n
  let D := (Prod.snd : CompleteDecoration × FiniteTree → _) ⁻¹' (F ⁻¹' G)
  have hs : MeasurableSet S := (measurable_largeSide n).preimage measurable_fst
  have hd : MeasurableSet D := (hG.preimage hF).preimage measurable_snd
  refine le_trans (b := recordedJointLaw n (Sum.inr '' D)) ?_ (measure_mono ?_)
  · change b * recordedJointLaw n (Sum.inr '' S) ≤ _
    rw [actual_recordedJointLaw_conditional_child _ S hs,
      actual_recordedJointLaw_conditional_child _ D hd,
      Measure.bind_apply hs (retainedChildKernel n).measurable.aemeasurable,
      Measure.bind_apply hd (retainedChildKernel n).measurable.aemeasurable,
      ← lintegral_const_mul _ ((retainedChildKernel n).measurable_coe hs)]
    refine lintegral_mono fun d => ?_
    rw [retainedChildKernel_apply n d S hs,retainedChildKernel_apply n d D hd]
    by_cases hl : d ∈ largeSide n
    · have hu : (fun t : FiniteTree => (d,t)) ⁻¹' S = univ := by ext; simp [S,hl]
      change n / 2 < n - completeSideMass d at hl
      let _ := conditionedChild_probability (n - completeSideMass d) (by omega)
      rw [hu]
      change b * conditionedChild (n - completeSideMass d) univ ≤
        conditionedChild (n - completeSideMass d) (F ⁻¹' G)
      rw [measure_univ,mul_one]
      exact h _ hl
    · have he : (fun t : FiniteTree => (d,t)) ⁻¹' S = ∅ := by ext; simp [S,hl]
      rw [he,measure_empty,mul_zero]
      exact zero_le
  · rintro _ ⟨p,hp,rfl⟩
    exact hp

def markedReadProbability (F : FiniteTree → X) (x : X)
    (k : ℕ) : ProbabilityMeasure X :=
  ProbabilityMeasure.map
    (⟨recordedJointLaw (k + 2),recorded_prob k⟩ : ProbabilityMeasure JointCemetery)
    (markedRead F x)

def leafProbability (F : FiniteTree → X) (k : ℕ) : ProbabilityMeasure X :=
  ProbabilityMeasure.map
    (⟨conditionedChild (k + 1),conditionedChild_probability _ (Nat.succ_pos k)⟩ :
    ProbabilityMeasure FiniteTree) F

variable [TopologicalSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X]

theorem markedRead_tendsto_of_live (F : FiniteTree → X) (hF : Measurable F) (x : X)
    (μ : ProbabilityMeasure X) (h : Tendsto (leafProbability F) atTop (𝓝 μ))
    (hLive : ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      ENNReal.ofReal (1 - ε) ≤ recordedJointLaw (k + 2) (liveMark (k + 2))) :
    Tendsto (markedReadProbability F x) atTop (𝓝 μ) := by
  apply tendsto_of_forall_isOpen_le_liminf_nat'
  intro G hG
  apply le_of_forall_lt_imp_le_of_dense
  intro b hb
  have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hG
  obtain ⟨a,ha⟩ := eventually_atTop.1 (eventually_lt_of_lt_liminf (hb.trans_le hlim))
  have he : Tendsto (fun ε : ℝ => ENNReal.ofReal (1 - ε)) (𝓝[>] 0) (𝓝 1) := by
    simpa using ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))))
  have hm : Tendsto (fun ε : ℝ => b * ENNReal.ofReal (1 - ε)) (𝓝[>] 0) (𝓝 b) := by
    simpa using ENNReal.Tendsto.const_mul (a := b) he (Or.inl one_ne_zero)
  apply le_of_tendsto hm
  filter_upwards [eventually_mem_nhdsWithin] with ε hε
  refine le_liminf_of_le (h := ?_)
  filter_upwards [hLive ε hε,eventually_ge_atTop (2 * a)] with k hk hka
  change _ ≤ (recordedJointLaw (k + 2)).map (markedRead F x) G
  rw [Measure.map_apply (measurable_markedRead hF x) hG.measurableSet]
  refine (mul_le_mul_right hk b).trans (markedRead_lower _ hF _ hG.measurableSet _ ?_)
  rintro (_ | j) hj
  · omega
  have hh := ha j (by omega)
  change b < (conditionedChild (j+1)).map F G at hh
  rw [Measure.map_apply hF hG.measurableSet] at hh
  exact hh.le

theorem large_side_live :
    ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      ENNReal.ofReal (1 - ε) ≤ recordedJointLaw (k + 2) (liveMark (k + 2)) := by
  intro ε hε
  obtain ⟨_,h⟩ := RawRootDecorationTV.original_recorded_large_child_size_tight ε hε
  filter_upwards [h] with k hk
  rw [recordedJointLaw,Measure.map_apply (measurable_jointCode _) (measurable_liveMark _)]
  refine (ENNReal.ofReal_le_ofReal hk).trans (ENNReal.ofReal_toReal_le.trans (measure_mono ?_))
  rintro d ⟨C,t,hj,_,htree,ht⟩
  change jointCode (k + 2) d ∈ liveMark (k + 2)
  rw [hj]
  refine ⟨(C,t),?_,rfl⟩
  change (k + 2) / 2 < k + 2 - completeSideMass C
  omega

/-- A weak limit for fixed-size half-type trees transfers to the actual
recorded child of the finite forest, with no change of scale in the test. -/
theorem markedRead_tendsto (F : FiniteTree → X) (hF : Measurable F) (x : X)
    (μ : ProbabilityMeasure X) (h : Tendsto (leafProbability F) atTop (𝓝 μ)) :
    Tendsto (markedReadProbability F x) atTop (𝓝 μ) :=
  markedRead_tendsto_of_live F hF x μ h large_side_live

end WP.V5.Brownian.BC.SelectedChildJoint
