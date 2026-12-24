import Papers.WP.Proof.RandomGeometry.V5BCNative.PrefixTV.SizeAtoms
import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineSource.Cylinders

/-! The oriented physical splitting formula on the canonical BC spine and
its exact conditional continuation law. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace WP.V5.Brownian.BC

open Common Common.Followup SpineSizeBounds PrefixSizeControl SourceConstruction
open WP.V5.Brownian.TerminalDictionary
open Set MeasureTheory ProbabilityTheory Preorder
open scoped ENNReal

/-- On either physical orientation the joint law of actual split angles and
the complete finite child has the literal density in (Y.2). -/
theorem actual_oriented_spine_split_rectangle (θ : SpineType) (orientation : Bool)
    (A : Set (ℝ×ℝ)) (T : Set FiniteTree) (hA : MeasurableSet A) (hT : MeasurableSet T) :
    spineStepMeasure θ.val ({orientation} ×ˢ (A×ˢ T)) =
      ∫⁻ ab in A, ENNReal.ofReal (orientedSplitDensity θ.val ab.1 ab.2) *
        criticalTreeMeasure ab.1 T ∂volume := by
  let φ (ab : ℝ×ℝ) := criticalTreeMeasure ab.1 T
  let d (ab : ℝ×ℝ) := ENNReal.ofReal (orientedSplitDensity θ.val ab.1 ab.2)
  have hφ : Measurable φ := ((Measure.measurable_coe hT).comp measurable_criticalTreeMeasure).comp measurable_fst
  have hd : Measurable d := measurable_orientedSplitDensity_fixed θ.val
  rw [spineStepMeasure_eq_branch,Measure.prod_prod,Measure.count_singleton,one_mul]
  have hBind : branchMeasure θ.val (A×ˢ T) = ∫⁻ ab, branchKernel ab (A×ˢ T) ∂splitAngleMeasure θ.val := by
    exact Measure.bind_apply (hA.prod hT) branchKernel.aemeasurable
  rw [hBind]
  have hρ : (∫⁻ ab, branchKernel ab (A×ˢ T) ∂splitAngleMeasure θ.val) =
      ∫⁻ ab,A.indicator φ ab ∂splitAngleMeasure θ.val := by
    apply lintegral_congr_ae
    filter_upwards [criticalChildKernel_eq_ae_split θ.val] with ab hab
    have hm : Measurable (fun t : FiniteTree => (ab,t)) := measurable_const.prodMk measurable_id
    rw [branchKernel_apply,hab,Measure.map_apply hm (hA.prod hT)]
    by_cases habA : ab∈A
    · have he : (fun t : FiniteTree => (ab,t)) ⁻¹' (A×ˢ T)=T := by ext t; simp [habA]
      rw [he,indicator_of_mem habA]
    · have he : (fun t : FiniteTree => (ab,t)) ⁻¹' (A×ˢ T)=∅ := by ext t; simp [habA]
      rw [he,measure_empty,indicator_of_notMem habA]
  rw [hρ]
  change (∫⁻ ab,A.indicator φ ab ∂volume.withDensity d) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hd (hφ.indicator hA),←lintegral_indicator hA]
  apply lintegral_congr
  intro ab
  by_cases hab : ab∈A <;> simp [hab,d,φ]

/-- Counting the two actual orientations gives half the total mass for each,
with no further normalization of the oriented density. -/
theorem actual_oriented_spine_split_mass (θ : SpineType) (orientation : Bool) :
    spineStepMeasure θ.val ({orientation} ×ˢ (univ : Set ((ℝ×ℝ)×FiniteTree))) =
      (2:ℝ≥0∞)⁻¹ := by
  let _ := spineStep_probability_from_BC θ
  have h := measure_univ (μ:=spineStepMeasure θ.val)
  rw [spineStepMeasure_eq_branch,←univ_prod_univ,Measure.prod_prod] at h
  have hC : (Measure.count : Measure Bool) univ = 2 := by
    rw [←(Finset.coe_univ : ((Finset.univ : Finset Bool) : Set Bool)=univ),
      Measure.count_apply_finset,Finset.card_univ,Fintype.card_bool]
    norm_num
  have h2 : (2:ℝ≥0∞)*branchMeasure θ.val univ=1 := by rwa [hC] at h
  rw [spineStepMeasure_eq_branch,Measure.prod_prod,Measure.count_singleton,one_mul]
  have hh := congrArg (fun d : ℝ≥0∞ => (2:ℝ≥0∞)⁻¹*d) h2
  simpa only [←mul_assoc,ENNReal.inv_mul_cancel (by norm_num : (2:ℝ≥0∞)≠0)
    (by norm_num : (2:ℝ≥0∞)≠⊤),one_mul,mul_one] using hh

private def spineStartHistory (s : SpineStep) (_ : Finset.Iic (0:ℕ)) : SpineStep := s

private theorem measurable_spineStartHistory : Measurable spineStartHistory :=
  measurable_pi_iff.mpr fun _ => measurable_id

/-- The full original trajectory law, as a kernel in its initial type. -/
def actualSpineTrajectoryKernel : Kernel SpineType Trajectory :=
  (Kernel.traj historyKernel 0) ∘ₖ (actualStepKernel.map spineStartHistory)

theorem actualSpineTrajectoryKernel_apply (θ : SpineType) :
    actualSpineTrajectoryKernel θ=rawLaw θ := by
  rw [actualSpineTrajectoryKernel,Kernel.comp_apply,Kernel.map_apply _ measurable_spineStartHistory]
  rfl

instance : IsMarkovKernel actualSpineTrajectoryKernel := by
  constructor
  intro θ
  rw [actualSpineTrajectoryKernel_apply]
  infer_instance

/-- The original continuation kernel depends on the infinite-child angle
alone and equals its actual continuation law at valid angles. -/
def actualSpineContinuation : Kernel SpineStep Trajectory :=
  actualSpineTrajectoryKernel.comap (fun s => validAngle (continuationType s))
    (measurable_validAngle.comp measurable_continuationType)

private theorem actualSpineContinuation_apply (s : SpineStep) :
    actualSpineContinuation s = rawLaw (validAngle (continuationType s)) :=
  actualSpineTrajectoryKernel_apply _

theorem actualSpineContinuation_apply_of_valid (s : SpineStep)
    (hs : continuationType s∈Ico 0 Real.pi) :
    actualSpineContinuation s=rawLaw ⟨continuationType s,hs⟩ := by
  rw [actualSpineContinuation_apply]
  exact congrArg rawLaw (validAngle_of_valid _ hs)

private def spineCons (q : SpineStep×Trajectory) : Trajectory
  | 0 => q.1
  | n+1 => q.2 n

private theorem measurable_spineCons : Measurable spineCons := by
  apply measurable_pi_iff.mpr
  intro n
  cases n with
  | zero => exact measurable_fst
  | succ n => exact (measurable_pi_apply n).comp measurable_snd

private theorem takePrefix_spineCons (h : ℕ) (q : SpineStep×Trajectory) :
    takePrefix (h+1) (spineCons q) = Fin.cons q.1 (takePrefix h q.2) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Fin.cons_zero]
    rfl
  · rw [Fin.cons_succ]
    rfl

private theorem trajectory_eq_of_prefix_eq (μ ν : Measure Trajectory) [IsFiniteMeasure μ]
    (h : ∀ n, μ.map (takePrefix n)=ν.map (takePrefix n)) :
    μ=ν := by
  apply Measure.ext_of_generateFrom_of_cover_subset
    (S:=measurableCylinders (fun _ : ℕ => SpineStep)) (T:={univ})
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  · intro t ht
    have ht' : t=univ := Set.mem_singleton_iff.mp ht
    subst t
    rw [←cylinder_univ (Finset.Iic (0:ℕ))]
    exact cylinder_mem_measurableCylinders _ _ MeasurableSet.univ
  · exact Set.countable_singleton _
  · simp
  · intro t _
    exact measure_ne_top _ _
  · intro t ht
    obtain ⟨N,S,hS,rfl⟩ : ∃ N S, MeasurableSet S ∧ t=cylinder (Finset.Iic N) S := by
      simpa [measurableCylinders_nat] using ht
    let back (p : PrefixData (N+1)) (i : Finset.Iic N) : SpineStep :=
      p ⟨i.val,Nat.lt_succ_of_le (Finset.mem_Iic.mp i.property)⟩
    have hb : Measurable back := measurable_pi_iff.mpr fun i => measurable_pi_apply _
    have he : frestrictLe N = back ∘ takePrefix (N+1) := rfl
    have hm : μ.map (frestrictLe N)=ν.map (frestrictLe N) := by
      rw [he,←Measure.map_map hb (Common.measurable_takePrefix _),
        ←Measure.map_map hb (Common.measurable_takePrefix _),h]
    change μ ((frestrictLe N) ⁻¹' S)=ν ((frestrictLe N) ⁻¹' S)
    rw [←Measure.map_apply (measurable_frestrictLe N) hS,
      ←Measure.map_apply (measurable_frestrictLe N) hS,hm]

instance : IsMarkovKernel actualSpineContinuation := by
  unfold actualSpineContinuation
  infer_instance

/-- The full infinite spine has its original head law, followed by the
original independent continuation at the infinite-child angle. The
kernel forgets the finite tree and the orientation. -/
theorem actual_spine_head_and_continuation_law (θ : SpineType) :
    (rawLaw θ).map (fun ω => (ω 0,fun n => ω (n+1))) =
      (spineStepMeasure θ.val) ⊗ₘ actualSpineContinuation := by
  let _ := spineStep_probability_from_BC θ
  let μ := (spineStepMeasure θ.val) ⊗ₘ actualSpineContinuation
  have hCons : μ.map spineCons=rawLaw θ := by
    let _ : IsFiniteMeasure (μ.map spineCons) := ⟨by
      rw [Measure.map_apply measurable_spineCons MeasurableSet.univ,preimage_univ,measure_univ]
      exact ENNReal.one_lt_top⟩
    apply trajectory_eq_of_prefix_eq
    intro h
    rw [Measure.map_map (Common.measurable_takePrefix h) measurable_spineCons,rawLaw_cylinders]
    cases h with
    | zero =>
      have hZero : takePrefix 0 ∘ spineCons = fun _ : SpineStep×Trajectory => fun i => Fin.elim0 i := by
        funext p i
        exact Fin.elim0 i
      rw [hZero,Measure.map_const,measure_univ,one_smul]
      rfl
    | succ h =>
      rw [←orderedPrefixKernel_eq_actual (h+1) θ]
      apply Measure.ext_of_lintegral
      intro f hf
      rw [lintegral_map hf ((Common.measurable_takePrefix (h+1)).comp measurable_spineCons),
        ordered_integral_cons h θ f hf]
      simp only [Function.comp_def,takePrefix_spineCons]
      have hG : Measurable (fun q : SpineStep×Trajectory => f (Fin.cons q.1 (takePrefix h q.2))) :=
        (hf.comp (measurable_cons h)).comp
          (measurable_fst.prodMk ((Common.measurable_takePrefix h).comp measurable_snd))
      rw [show μ=(spineStepMeasure θ.val) ⊗ₘ actualSpineContinuation from rfl,
        Measure.lintegral_compProd hG,actualStepKernel_apply]
      apply lintegral_congr
      intro s
      have hF : Measurable (fun p : PrefixData h => f (Fin.cons s p)) :=
        (hf.comp (measurable_cons h)).comp (measurable_const.prodMk measurable_id)
      rw [actualSpineContinuation_apply,
        ←lintegral_map hF (Common.measurable_takePrefix h),
        rawLaw_cylinders,orderedPrefixKernel_eq_actual]
  let uncons (ω : Trajectory) : SpineStep×Trajectory := (ω 0,fun n=>ω (n+1))
  have hUncons : Measurable uncons :=
    (measurable_pi_apply 0).prodMk
      (measurable_pi_iff.mpr fun n => measurable_pi_apply (n+1))
  change (rawLaw θ).map uncons=μ
  rw [←hCons,Measure.map_map hUncons measurable_spineCons]
  have hInv : uncons ∘ spineCons = id := by rfl
  rw [hInv,Measure.map_id]

/-- The same head and continuation decomposition on the native admissible
spine, whose projected trajectory is almost surely strictly valid. -/
theorem actual_strict_spine_head_and_continuation_law (θ : SpineType) :
    (strictLaw θ).map (fun ω => (ω.val 0,fun n => ω.val (n+1))) =
      (spineStepMeasure θ.val) ⊗ₘ actualSpineContinuation := by
  let uncons (ω : Trajectory) : SpineStep×Trajectory := (ω 0,fun n => ω (n+1))
  have hm : Measurable uncons :=
    (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun n => measurable_pi_apply (n+1))
  change (strictLaw θ).map (uncons ∘ Subtype.val)=_
  rw [←Measure.map_map hm measurable_subtype_coe,strictLaw_map]
  exact actual_spine_head_and_continuation_law θ


#print axioms actual_oriented_spine_split_rectangle
#print axioms actual_strict_spine_head_and_continuation_law
end WP.V5.Brownian.BC
