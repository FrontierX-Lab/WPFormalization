import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.FullPrefixLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.CylinderInduction
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! Bounded source-only replay of already frozen actual tree proofs.
The canonical complete-side-tree source and normalizations are now genuinely
proved. Historical comments calling them ordinary inputs do not describe
the current mathematical closure; no such result is assumed here. -/


/-! The actual ordinary finite-child size law at EVERY valid incoming type.
This prepares the literal sibling masses in the pinned Markov spine; no
independence of successive masses or desired prefix estimate is assumed. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.SpineSizeBounds
open Common Common.Followup

def childSizeLaw (θ : ℝ) : Measure ℕ := (criticalTreeMeasure θ).map nonrootLeaves

theorem childSizeLaw_probability (θ : SpineType) : IsProbabilityMeasure (childSizeLaw θ.val) := by
  let := (finite_and_critical_probability θ.val θ.property 1 (by omega)).2.2
  unfold childSizeLaw
  infer_instance

theorem childSizeLaw_atom (θ : ℝ) (m : ℕ) :
    childSizeLaw θ {m} = criticalTreeMeasure θ {t | t.1.numLeaves=m} := by
  rw [childSizeLaw,Measure.map_apply measurable_nonrootLeaves (measurableSet_singleton m)]
  rfl

theorem childSizeLaw_zero_atom (θ : ℝ) : childSizeLaw θ {0}=0 := by
  rw [childSizeLaw_atom]
  have he : {t : FiniteTree | t.1.numLeaves=0}=∅ := by
    ext t
    simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false]
    exact Nat.ne_of_gt t.1.numLeaves_pos
  rw [he,measure_empty]

theorem childSizeLaw_uniform_power_bound : ∃ C : ℝ, 0<C ∧
    ∀ θ : SpineType, ∀ m : ℕ, 0 < m → childSizeLaw θ.val {m} ≤
      ENNReal.ofReal (C*(m:ℝ)^(-((3:ℝ)/2))) := by
  obtain ⟨C,hC,hTotal⟩ := tree_coefficient_asymptotic_and_uniform_bound.2
  refine ⟨C,hC,?_⟩
  intro θ m hm
  let := childSizeLaw_probability θ
  have h := hTotal θ.val θ.property (m+1) (by omega)
  have he : {t : FiniteTree | t.1.numLeaves+1=m+1}={t | t.1.numLeaves=m} := by ext t; simp
  rw [he] at h
  have hR : (childSizeLaw θ.val {m}).toReal ≤ C*((m+1:ℕ):ℝ)^(-((3:ℝ)/2)) := by
    simpa only [measureReal_def,neg_div,childSizeLaw_atom] using h
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hp := Real.rpow_le_rpow_of_nonpos hmR
    (show (m:ℝ) ≤ ((m+1:ℕ):ℝ) by exact_mod_cast Nat.le_succ m)
    (by norm_num : -((3:ℝ)/2)≤0)
  calc
    childSizeLaw θ.val {m}=ENNReal.ofReal ((childSizeLaw θ.val {m}).toReal) :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (C*((m+1:ℕ):ℝ)^(-((3:ℝ)/2))) := ENNReal.ofReal_le_ofReal hR
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hp hC.le)

end WP.V5.Brownian.BC.SpineSizeBounds


/-! A finite version of the SAME actual critical child kernel, zero only
outside the published valid incoming-type interval. On valid split angles it
is literally the original child measure. This supplies finite-kernel Giry
infrastructure for the real spine-size estimate, not an arbitrary model. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace WP.V5.Brownian.BC.SpineSizeBounds
open Common Common.Followup

open _root_.Classical in
def criticalChildKernel : Kernel ℝ FiniteTree where
  toFun θ := if θ∈Ico 0 Real.pi then criticalTreeMeasure θ else 0
  measurable' := Measurable.ite measurableSet_Ico measurable_criticalTreeMeasure measurable_const

theorem criticalChildKernel_apply (θ : SpineType) : criticalChildKernel θ.val=criticalTreeMeasure θ.val := by
  change (if θ.val∈Ico 0 Real.pi then criticalTreeMeasure θ.val else 0)=_
  rw [ite_eq_left θ.property]

instance criticalChildKernel_finite : IsFiniteKernel criticalChildKernel := by
  constructor
  refine ⟨1,by simp,?_⟩
  intro θ
  by_cases hθ : θ∈Ico 0 Real.pi
  · have he := criticalChildKernel_apply ⟨θ,hθ⟩
    rw [he]
    let := (finite_and_critical_probability θ hθ 1 (by omega)).2.2
    simp
  · change (if θ∈Ico 0 Real.pi then criticalTreeMeasure θ else 0) univ ≤ 1
    rw [ite_eq_right hθ]
    simp

theorem measurable_orientedSplitDensity_fixed (θ : ℝ) :
    Measurable (fun ab : ℝ×ℝ => ENNReal.ofReal (orientedSplitDensity θ ab.1 ab.2)) := by
  have hdom : MeasurableSet {ab : ℝ×ℝ |
      0≤ab.1 ∧ 0≤ab.2 ∧ θ<ab.1+ab.2 ∧ ab.1+ab.2<Real.pi} :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_const measurable_snd).inter
        ((measurableSet_lt measurable_const (measurable_fst.add measurable_snd)).inter
          (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const)))
  unfold orientedSplitDensity
  exact (Measurable.ite hdom
    (((measurable_Fcrit.comp measurable_fst).mul (measurable_H.comp measurable_snd)).div_const _)
    measurable_const).ennreal_ofReal

theorem splitAngle_ae_childType (θ : ℝ) :
    ∀ᵐ ab ∂splitAngleMeasure θ, ab.1∈Ico 0 Real.pi := by
  rw [splitAngleMeasure,ae_withDensity_iff (measurable_orientedSplitDensity_fixed θ)]
  apply Eventually.of_forall
  intro ab hn
  have hg : 0≤ab.1 ∧ 0≤ab.2 ∧ θ<ab.1+ab.2 ∧ ab.1+ab.2<Real.pi := by
    by_contra hg
    simp [orientedSplitDensity,hg] at hn
  exact ⟨hg.1,by linarith [hg.2.1,hg.2.2.2]⟩

theorem splitAngle_ae_continuationType (θ : ℝ) :
    ∀ᵐ ab ∂splitAngleMeasure θ, ab.2∈Ico 0 Real.pi := by
  rw [splitAngleMeasure,ae_withDensity_iff (measurable_orientedSplitDensity_fixed θ)]
  apply Eventually.of_forall
  intro ab hn
  have hg : 0≤ab.1 ∧ 0≤ab.2 ∧ θ<ab.1+ab.2 ∧ ab.1+ab.2<Real.pi := by
    by_contra hg
    simp [orientedSplitDensity,hg] at hn
  exact ⟨hg.2.1,by linarith [hg.1,hg.2.2.2]⟩

theorem criticalChildKernel_eq_ae_split (θ : ℝ) :
    ∀ᵐ ab ∂splitAngleMeasure θ, criticalChildKernel ab.1=criticalTreeMeasure ab.1 := by
  filter_upwards [splitAngle_ae_childType θ] with ab hab
  exact criticalChildKernel_apply ⟨ab.1,hab⟩

end WP.V5.Brownian.BC.SpineSizeBounds


/-! The real oriented split/side-tree branch measure is exactly a finite
kernel composed with its literal split-angle measure. No change of actual
law: the auxiliary zero outside valid types is removed by an OWN a.e. proof. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace WP.V5.Brownian.BC.SpineSizeBounds
open Common Common.Followup

def branchKernel : Kernel (ℝ×ℝ) ((ℝ×ℝ)×FiniteTree) :=
  (Kernel.id : Kernel (ℝ×ℝ) (ℝ×ℝ)) ×ₖ criticalChildKernel.comap Prod.fst measurable_fst

instance branchKernel_finite : IsFiniteKernel branchKernel := by
  unfold branchKernel
  infer_instance

theorem branchKernel_apply (ab : ℝ×ℝ) :
    branchKernel ab=(criticalChildKernel ab.1).map (fun t : FiniteTree => (ab,t)) := by
  rw [branchKernel,Kernel.prod_apply,Kernel.id_apply,Kernel.comap_apply,Measure.dirac_prod]

def branchMeasure (θ : ℝ) : Measure ((ℝ×ℝ)×FiniteTree) := branchKernel ∘ₘ splitAngleMeasure θ

theorem branchMeasure_eq_actual (θ : ℝ) : branchMeasure θ=
    (splitAngleMeasure θ).bind (fun ab => (criticalTreeMeasure ab.1).map (fun t : FiniteTree => (ab,t))) := by
  apply Measure.bind_congr_right
  filter_upwards [criticalChildKernel_eq_ae_split θ] with ab hab
  rw [branchKernel_apply,hab]

instance splitAngleMeasure_sfinite (θ : ℝ) : SFinite (splitAngleMeasure θ) := by
  unfold splitAngleMeasure
  infer_instance

instance branchMeasure_sfinite (θ : ℝ) : SFinite (branchMeasure θ) := by
  unfold branchMeasure
  infer_instance

theorem spineStepMeasure_eq_branch (θ : ℝ) :
    spineStepMeasure θ=(Measure.count : Measure Bool).prod (branchMeasure θ) := by
  rw [branchMeasure_eq_actual]
  rfl

instance spineStepMeasure_sfinite (θ : ℝ) : SFinite (spineStepMeasure θ) := by
  rw [spineStepMeasure_eq_branch]
  infer_instance

end WP.V5.Brownian.BC.SpineSizeBounds


/-! Uniform actual sibling-size atom control in the literal two-orientation
spine step law. The bound is RELATIVE to its true total mass, so normalization
is not assumed from a density formula, even at exceptional incoming types. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace WP.V5.Brownian.BC.SpineSizeBounds
open Common Common.Followup

def branchSizeEvent (m : ℕ) : Set ((ℝ×ℝ)×FiniteTree) := {q | q.2.1.numLeaves=m}
def stepSizeEvent (m : ℕ) : Set SpineStep := {s | stepMass s=m}

theorem measurableSet_branchSizeEvent (m : ℕ) : MeasurableSet (branchSizeEvent m) :=
  (measurable_nonrootLeaves.comp measurable_snd) (measurableSet_singleton m)

theorem branchKernel_size_atom_le (B : ℝ≥0∞) (m : ℕ)
    (hB : ∀ a : SpineType, childSizeLaw a.val {m} ≤ B) (ab : ℝ×ℝ) :
    branchKernel ab (branchSizeEvent m) ≤ B*branchKernel ab univ := by
  have hm : Measurable (fun t : FiniteTree => (ab,t)) := measurable_const.prodMk measurable_id
  rw [branchKernel_apply,Measure.map_apply hm (measurableSet_branchSizeEvent m),
    Measure.map_apply hm MeasurableSet.univ,preimage_univ]
  by_cases ha : ab.1∈Ico 0 Real.pi
  · rw [criticalChildKernel_apply ⟨ab.1,ha⟩]
    let := (finite_and_critical_probability ab.1 ha 1 (by omega)).2.2
    rw [measure_univ,mul_one]
    exact (childSizeLaw_atom ab.1 m) ▸ hB ⟨ab.1,ha⟩
  · have he : criticalChildKernel ab.1=0 := by
      change (if ab.1∈Ico 0 Real.pi then criticalTreeMeasure ab.1 else 0)=0
      rw [ite_eq_right ha]
    rw [he]
    simp

theorem branchMeasure_size_atom_le (B : ℝ≥0∞) (m : ℕ)
    (hB : ∀ a : SpineType, childSizeLaw a.val {m} ≤ B) (θ : ℝ) :
    branchMeasure θ (branchSizeEvent m) ≤ B*branchMeasure θ univ := by
  change (splitAngleMeasure θ).bind branchKernel (branchSizeEvent m) ≤
    B*((splitAngleMeasure θ).bind branchKernel univ)
  rw [Measure.bind_apply (measurableSet_branchSizeEvent m) branchKernel.aemeasurable,
    Measure.bind_apply MeasurableSet.univ branchKernel.aemeasurable]
  calc
    _ ≤ ∫⁻ ab, B*branchKernel ab univ ∂splitAngleMeasure θ :=
      lintegral_mono (branchKernel_size_atom_le B m hB)
    _ = _ := lintegral_const_mul B ((Measure.measurable_coe MeasurableSet.univ).comp branchKernel.measurable)

theorem stepSizeEvent_eq_product (m : ℕ) :
    stepSizeEvent m=(univ : Set Bool) ×ˢ branchSizeEvent m := by
  ext s
  simp [stepSizeEvent,branchSizeEvent,stepMass,sideTree,nonrootLeaves]

theorem spineStepMeasure_size_atom_le (B : ℝ≥0∞) (m : ℕ)
    (hB : ∀ a : SpineType, childSizeLaw a.val {m} ≤ B) (θ : ℝ) :
    spineStepMeasure θ (stepSizeEvent m) ≤ B*spineStepMeasure θ univ := by
  rw [spineStepMeasure_eq_branch,stepSizeEvent_eq_product,Measure.prod_prod]
  calc
    _ ≤ (Measure.count : Measure Bool) univ*(B*branchMeasure θ univ) :=
      mul_le_mul_of_nonneg_left (branchMeasure_size_atom_le B m hB θ) (by positivity)
    _ = _ := by
      have he := Measure.prod_prod (μ := (Measure.count : Measure Bool)) (ν := branchMeasure θ)
        (univ : Set Bool) (univ : Set ((ℝ×ℝ)×FiniteTree))
      rw [univ_prod_univ] at he
      rw [he]
      ac_rfl

theorem spineStepMeasure_uniform_power_atom_bound : ∃ C : ℝ, 0 < C ∧
    ∀ θ : ℝ, ∀ m : ℕ, 0 < m → spineStepMeasure θ (stepSizeEvent m) ≤
      ENNReal.ofReal (C*(m:ℝ)^(-((3:ℝ)/2)))*spineStepMeasure θ univ := by
  obtain ⟨C,hC,hTail⟩ := childSizeLaw_uniform_power_bound
  refine ⟨C,hC,?_⟩
  intro θ m hm
  exact spineStepMeasure_size_atom_le _ m (fun a => hTail a m hm) θ

end WP.V5.Brownian.BC.SpineSizeBounds


/-! Actual one-step law and first sibling size of the pinned ordinary spine.
Probability follows from its literal source cylinders, not a density-mass
assumption. No source existence, geometry or prefix-limit field is added. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace WP.V5.Brownian.BC.SpineSizeBounds
open Common Common.Followup

def onePrefix (s : SpineStep) : PrefixData 1 := fun _ => s

theorem measurable_onePrefix : Measurable onePrefix :=
  measurable_pi_iff.mpr (fun _ => measurable_id)

theorem prefixMeasure_one_map (θ : ℝ) :
    prefixMeasure 1 θ=(spineStepMeasure θ).map onePrefix := by
  have hk : (fun s : SpineStep => (prefixMeasure 0 (continuationType s)).map (Fin.cons s))=
      fun s => Measure.dirac (onePrefix s) := by
    funext s
    have hm : Measurable (fun p : PrefixData 0 => (Fin.cons s p : PrefixData 1)) := by
      apply measurable_pi_iff.mpr
      intro i
      fin_cases i
      exact measurable_const
    rw [prefixMeasure,Measure.map_dirac' hm]
    congr 1
    funext i
    fin_cases i
    rfl
  calc
    _ = (spineStepMeasure θ).bind (fun s => Measure.dirac (onePrefix s)) :=
      congrArg (fun f => (spineStepMeasure θ).bind f) hk
    _ = _ := Measure.bind_dirac_eq_map _ measurable_onePrefix

theorem source_head_map (θ : SpineType) (S : ClassicalSpineSource θ) :
    S.probability.map (fun w => w.val 0)=spineStepMeasure θ.val := by
  have hh : Measurable (fun p : PrefixData 1 => p 0) := measurable_pi_apply 0
  calc
    _ = (S.probability.map (fun w => takePrefix 1 w.val)).map (fun p => p 0) :=
      (Measure.map_map hh (measurable_spinePrefix θ 1)).symm
    _ = (prefixMeasure 1 θ.val).map (fun p => p 0) := congrArg (fun μ => μ.map (fun p => p 0)) (S.cylinders 1)
    _ = ((spineStepMeasure θ.val).map onePrefix).map (fun p => p 0) :=
      congrArg (fun μ => μ.map (fun p => p 0)) (prefixMeasure_one_map θ.val)
    _ = spineStepMeasure θ.val := by
      rw [Measure.map_map hh measurable_onePrefix]
      exact Measure.map_id

theorem spineStepMeasure_probability_of_source (θ : SpineType) (S : ClassicalSpineSource θ) :
    IsProbabilityMeasure (spineStepMeasure θ.val) := by
  constructor
  have h := congrArg (fun μ => μ univ) (source_head_map θ S)
  have hh : Measurable (fun w : Spine θ.val => w.val 0) :=
    (measurable_pi_apply 0).comp measurable_subtype_coe
  have hm : (S.probability.map (fun w => w.val 0)) univ=1 :=
    (Measure.map_apply (μ := S.probability) hh MeasurableSet.univ).trans
      (show S.probability univ=1 from measure_univ)
  exact h.symm.trans hm

theorem source_first_size_atom_bound (θ : SpineType) (S : ClassicalSpineSource θ)
    (B : ℝ≥0∞) (m : ℕ) (hB : ∀ a : SpineType, childSizeLaw a.val {m}≤B) :
    S.probability {w | stepMass (w.val 0)=m} ≤ B := by
  have hm : MeasurableSet (stepSizeEvent m) :=
    (measurable_nonrootLeaves.comp measurable_snd.snd) (measurableSet_singleton m)
  have hh : Measurable (fun w : Spine θ.val => w.val 0) :=
    (measurable_pi_apply 0).comp measurable_subtype_coe
  have he : S.probability {w | stepMass (w.val 0)=m}=spineStepMeasure θ.val (stepSizeEvent m) := by
    have h := congrArg (fun μ => μ (stepSizeEvent m)) (source_head_map θ S)
    rw [Measure.map_apply hh hm] at h
    exact h
  let := spineStepMeasure_probability_of_source θ S
  rw [he]
  simpa only [measure_univ,mul_one] using spineStepMeasure_size_atom_le B m hB θ.val

theorem source_first_uniform_power_atom_bound : ∃ C : ℝ, 0 < C ∧
    ∀ θ : SpineType, ∀ S : ClassicalSpineSource θ, ∀ m : ℕ, 0 < m →
      S.probability {w | stepMass (w.val 0)=m} ≤ ENNReal.ofReal (C*(m:ℝ)^(-((3:ℝ)/2))) := by
  obtain ⟨C,hC,hTail⟩ := childSizeLaw_uniform_power_bound
  refine ⟨C,hC,?_⟩
  intro θ S m hm
  exact source_first_size_atom_bound θ S _ m (fun a => hTail a m hm)

end WP.V5.Brownian.BC.SpineSizeBounds


/-! Literal support/normalization helpers for actual finite spine cylinders.
Ordinary all-type Markov existence is the existing independent BC input; no
size, likelihood, coupling or limit conclusion is a Source field. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace WP.V5.Brownian.BC.PrefixSizeControl
open Common Common.Followup SpineSizeBounds

theorem spineStep_ae_continuationType (θ : SpineType) (S : ClassicalSpineSource θ) :
    ∀ᵐ s ∂spineStepMeasure θ.val, continuationType s∈Ico 0 Real.pi := by
  rw [←source_head_map θ S]
  have hh : Measurable (fun w : Spine θ.val => w.val 0) :=
    (measurable_pi_apply 0).comp measurable_subtype_coe
  have hp : MeasurableSet {s : SpineStep | continuationType s∈Ico 0 Real.pi} :=
    measurable_continuationType measurableSet_Ico
  apply (ae_map_iff hh.aemeasurable hp).mpr
  apply Eventually.of_forall
  intro w
  have hs : ValidStep θ.val (w.val 0) := w.property 0
  exact ⟨hs.2.1.le,by linarith [hs.1,hs.2.2.2.1]⟩

theorem spineStep_probability_from_BC (θ : SpineType) : IsProbabilityMeasure (spineStepMeasure θ.val) := by
  obtain ⟨S⟩ := classical_spine_source_exists θ
  exact spineStepMeasure_probability_of_source θ S

theorem mappedPrefixKernel_probability_from_BC (θ : SpineType) (h : ℕ) :
    IsProbabilityMeasure (mappedPrefixKernel h θ.val) := by
  let := infinite_prefix_probability_from_BC θ h
  constructor
  rw [mappedPrefixKernel_apply θ.val h]
  exact (Measure.map_apply (μ := WP.V5.BC.infinitePrefixMeasure θ.val h)
    (measurable_legacyPrefixToData h) MeasurableSet.univ).trans
      (show WP.V5.BC.infinitePrefixMeasure θ.val h univ=1 from measure_univ)

theorem mappedPrefixKernel_mass_from_BC (θ : SpineType) (h : ℕ) : mappedPrefixKernel h θ.val univ=1 := by
  let := mappedPrefixKernel_probability_from_BC θ h
  exact measure_univ

end WP.V5.Brownian.BC.PrefixSizeControl


/-! Measurable actual sibling-size positions and exact finite-cylinder head
and tail sections of the SAME append kernel. No probability bound is assumed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace WP.V5.Brownian.BC.PrefixSizeControl
open Common Common.Followup SpineSizeBounds

def positionSizeEvent (h : ℕ) (i : Fin h) (m : ℕ) : Set (PrefixData h) := {p | stepMass (p i)=m}

theorem measurable_stepMass : Measurable stepMass :=
  measurable_nonrootLeaves.comp measurable_snd.snd

theorem measurableSet_positionSizeEvent (h : ℕ) (i : Fin h) (m : ℕ) :
    MeasurableSet (positionSizeEvent h i m) :=
  (measurable_stepMass.comp (measurable_pi_apply i)) (measurableSet_singleton m)

theorem measurable_consPrefix (h : ℕ) (s : SpineStep) :
    Measurable (fun p : PrefixData h => (Fin.cons s p : PrefixData (h+1))) := by
  apply measurable_pi_iff.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact measurable_const
  · exact measurable_pi_apply j

theorem appendKernel_eq_mappedTail (h : ℕ) (s : SpineStep) :
    appendKernel h s=(mappedPrefixKernel h (continuationType s)).map (Fin.cons s) :=
  (appendKernel_apply h s).trans
    (congrArg (fun μ : Measure (PrefixData h) => μ.map
      (fun p : PrefixData h => (Fin.cons s p : PrefixData (h+1))))
        (mappedPrefixKernel_apply (continuationType s) h).symm)

theorem appendKernel_head_size (h : ℕ) (s : SpineStep) (m : ℕ)
    (hs : continuationType s∈Ico 0 Real.pi) :
    appendKernel h s (positionSizeEvent (h+1) 0 m)=
      (if stepMass s=m then (1:ℝ≥0∞) else 0) := by
  rw [appendKernel_eq_mappedTail,Measure.map_apply (measurable_consPrefix h s)
    (measurableSet_positionSizeEvent (h+1) 0 m)]
  by_cases hm : stepMass s=m
  · have he : (Fin.cons s) ⁻¹' positionSizeEvent (h+1) 0 m=univ := by
      ext p
      simp [positionSizeEvent,hm]
    rw [he,mappedPrefixKernel_mass_from_BC ⟨continuationType s,hs⟩ h,ite_eq_left hm]
  · have he : (Fin.cons s) ⁻¹' positionSizeEvent (h+1) 0 m=∅ := by
      ext p
      simp [positionSizeEvent,hm]
    rw [he,measure_empty,ite_eq_right hm]

theorem appendKernel_succ_size (h : ℕ) (s : SpineStep) (i : Fin h) (m : ℕ) :
    appendKernel h s (positionSizeEvent (h+1) i.succ m)=
      mappedPrefixKernel h (continuationType s) (positionSizeEvent h i m) := by
  rw [appendKernel_eq_mappedTail,Measure.map_apply (measurable_consPrefix h s)
    (measurableSet_positionSizeEvent (h+1) i.succ m)]
  rfl

theorem mappedPrefixKernel_eq_actual (θ : SpineType) (h : ℕ) :
    mappedPrefixKernel h θ.val=prefixMeasure h θ.val :=
  (mappedPrefixKernel_apply θ.val h).trans (local_product_markov_cylinders θ h)

end WP.V5.Brownian.BC.PrefixSizeControl


/-! Every actual finite-cylinder sibling position has the same uniform
critical-child atom envelope. The Markov-tail normalization is the existing
ordinary BC existence input; no independence of sibling sizes is asserted. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace WP.V5.Brownian.BC.PrefixSizeControl
open Common Common.Followup SpineSizeBounds

theorem prefixMeasure_appendKernel (θ : SpineType) (h : ℕ) :
    prefixMeasure (h+1) θ.val = (spineStepMeasure θ.val).bind (fun s => appendKernel h s) := by
  rw [←local_product_markov_cylinders θ (h+1),actualCylinderRecursion θ h]
  congr 1
  funext s
  exact (appendKernel_apply h s).symm

theorem prefix_position_atom_le (B : ℝ≥0∞) (m : ℕ)
    (hB : ∀ a : SpineType, childSizeLaw a.val {m}≤B) :
    ∀ h : ℕ, ∀ θ : SpineType, ∀ i : Fin h,
      prefixMeasure h θ.val (positionSizeEvent h i m)≤B := by
  intro h
  induction h with
  | zero => intro θ i; exact Fin.elim0 i
  | succ h ih =>
    intro θ i
    obtain ⟨S⟩ := classical_spine_source_exists θ
    have hv := spineStep_ae_continuationType θ S
    let := spineStepMeasure_probability_of_source θ S
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [prefixMeasure_appendKernel θ h,Measure.bind_apply
        (measurableSet_positionSizeEvent (h+1) 0 m) (appendKernel h).measurable.aemeasurable]
      have hm : MeasurableSet (stepSizeEvent m) :=
        measurable_stepMass (measurableSet_singleton m)
      calc
        _ = ∫⁻ s, (stepSizeEvent m).indicator (fun _ => (1:ℝ≥0∞)) s ∂spineStepMeasure θ.val := by
          apply lintegral_congr_ae
          filter_upwards [hv] with s hs
          rw [appendKernel_head_size h s m hs]
          simp [Set.indicator_apply,stepSizeEvent]
        _ = spineStepMeasure θ.val (stepSizeEvent m) := lintegral_indicator_one hm
        _ ≤ B := by
          simpa only [measure_univ,mul_one] using spineStepMeasure_size_atom_le B m hB θ.val
    · rw [prefixMeasure_appendKernel θ h,Measure.bind_apply
        (measurableSet_positionSizeEvent (h+1) j.succ m) (appendKernel h).measurable.aemeasurable]
      calc
        _ ≤ ∫⁻ _ : SpineStep, B ∂spineStepMeasure θ.val := by
          apply lintegral_mono_ae
          filter_upwards [hv] with s hs
          rw [appendKernel_succ_size,mappedPrefixKernel_eq_actual ⟨continuationType s,hs⟩ h]
          exact ih ⟨continuationType s,hs⟩ j
        _ = B := by simp

theorem prefix_position_uniform_power_atom_bound : ∃ C : ℝ, 0 < C ∧
    ∀ h : ℕ, ∀ θ : SpineType, ∀ i : Fin h, ∀ m : ℕ, 0 < m →
      prefixMeasure h θ.val (positionSizeEvent h i m)≤ENNReal.ofReal (C*(m:ℝ)^(-((3:ℝ)/2))) := by
  obtain ⟨C,hC,hTail⟩ := childSizeLaw_uniform_power_bound
  refine ⟨C,hC,?_⟩
  intro h θ i m hm
  exact prefix_position_atom_le _ m (fun a => hTail a m hm) h θ i

theorem source_position_atom_le (θ : SpineType) (S : ClassicalSpineSource θ)
    (B : ℝ≥0∞) (m : ℕ) (hB : ∀ a : SpineType, childSizeLaw a.val {m}≤B)
    (h : ℕ) (i : Fin h) : S.probability {w | stepMass (w.val i.val)=m}≤B := by
  have he : S.probability {w | stepMass (w.val i.val)=m}=
      prefixMeasure h θ.val (positionSizeEvent h i m) := by
    have hc := congrArg (fun μ => μ (positionSizeEvent h i m)) (S.cylinders h)
    rw [Measure.map_apply (measurable_spinePrefix θ h) (measurableSet_positionSizeEvent h i m)] at hc
    exact hc
  rw [he]
  exact prefix_position_atom_le B m hB h θ i

theorem source_all_positions_uniform_power_atom_bound : ∃ C : ℝ, 0 < C ∧
    ∀ θ : SpineType, ∀ S : ClassicalSpineSource θ, ∀ i m : ℕ, 0 < m →
      S.probability {w | stepMass (w.val i)=m}≤ENNReal.ofReal (C*(m:ℝ)^(-((3:ℝ)/2))) := by
  obtain ⟨C,hC,hTail⟩ := childSizeLaw_uniform_power_bound
  refine ⟨C,hC,?_⟩
  intro θ S i m hm
  exact source_position_atom_le θ S _ m (fun a => hTail a m hm) (i+1) ⟨i,by omega⟩

end WP.V5.Brownian.BC.PrefixSizeControl


/-! The original prefixMass is exactly the sum of the actual nonroot
sibling sizes; no total-leaf/artificial-root shift is inserted. -/
noncomputable section
namespace WP.V5.Brownian.BC.PrefixSizeControl
open Common

theorem prefixMass_eq_sum (h : ℕ) : ∀ p : PrefixData h,
    prefixMass h p=∑ i : Fin h, stepMass (p i) := by
  induction h with
  | zero => intro p; simp [prefixMass]
  | succ h ih =>
    intro p
    rw [prefixMass,ih,Fin.sum_univ_succ]

end WP.V5.Brownian.BC.PrefixSizeControl

