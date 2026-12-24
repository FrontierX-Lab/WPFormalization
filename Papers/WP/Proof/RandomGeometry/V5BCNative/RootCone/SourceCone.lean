import Papers.WP.Proof.RandomGeometry.V5BCNative.RootCone.Boundary
import Mathlib.MeasureTheory.Constructions.Cylinders

noncomputable section
namespace WP.V5.Brownian.BC.RootCone
open Common Common.Followup MeasureTheory Set
open scoped ENNReal

/-- Uniqueness uses Mathlib's finite-measure cylinder theorem. The entire
initial type is external: `Trajectory` contains only the original full steps. -/
theorem trajectory_measure_ext (μ ν : Measure Trajectory) [IsFiniteMeasure μ]
    (hc : ∀ h : ℕ, 0 < h → μ.map (takePrefix h) = ν.map (takePrefix h)) : μ = ν := by
  apply MeasureTheory.ext_of_generate_finite (measurableCylinders (fun _ : ℕ => SpineStep))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  · intro C hC
    obtain ⟨s,A,hA,rfl⟩ := (mem_measurableCylinders C).mp hC
    let h := s.sup id + 1
    let r : PrefixData h → (i : s) → SpineStep := fun p i =>
      p ⟨i.val,by have := Finset.le_sup (f := id) i.property;dsimp only [id_eq] at this;dsimp [h];omega⟩
    have hr : Measurable r := by
      apply Measurable.of_eval
      intro i
      exact measurable_pi_apply _
    have he : cylinder s A = (takePrefix h) ⁻¹' (r ⁻¹' A) := by
      ext ω
      rfl
    rw [he,← Measure.map_apply (measurable_takePrefix h) (hr hA),
      ← Measure.map_apply (measurable_takePrefix h) (hr hA),hc h (by dsimp [h];omega)]
  · have he := congrArg (fun m : Measure (PrefixData 1) => m univ) (hc 1 (by omega))
    simpa only [Measure.map_apply (measurable_takePrefix 1) MeasurableSet.univ,preimage_univ] using he

def trajectoryCone (φ : ℝ) : Set Trajectory := {ω | ω 0 ∈ closedStepCone φ}

theorem measurableSet_trajectoryCone (φ : ℝ) : MeasurableSet (trajectoryCone φ) :=
  (measurableSet_closedStepCone φ).preimage (measurable_pi_apply 0)

def sourceTrajectoryLaw (θ : SpineType) (S : ClassicalSpineSource θ) : Measure Trajectory :=
  S.probability.map Subtype.val

theorem sourceTrajectoryLaw_cylinders (θ : SpineType) (S : ClassicalSpineSource θ) (h : ℕ) :
    (sourceTrajectoryLaw θ S).map (takePrefix h) = prefixMeasure h θ.val := by
  rw [sourceTrajectoryLaw,Measure.map_map (measurable_takePrefix h) measurable_subtype_coe]
  exact S.cylinders h

/-- Exact full-trajectory restriction on the SAME stored full side trees.
There is no theta0 coordinate whose supports could be disjoint. This is
stronger than merely comparing the angle chain. -/
theorem sourceTrajectoryLaw_restrict_cone (θ φ : SpineType) (hθφ : θ.val ≤ φ.val)
    (S : ClassicalSpineSource θ) (T : ClassicalSpineSource φ) :
    (sourceTrajectoryLaw θ S).restrict (trajectoryCone φ.val) =
      coneFactor θ.val φ.val • sourceTrajectoryLaw φ T := by
  have hμ : IsProbabilityMeasure (sourceTrajectoryLaw θ S) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr S.isProbability
  apply trajectory_measure_ext
  intro k hk
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have hpre : (takePrefix (h+1)) ⁻¹' {p : PrefixData (h+1) | p 0 ∈ closedStepCone φ.val} =
      trajectoryCone φ.val := by
    ext ω
    rfl
  rw [Measure.map_smul _ (measurable_takePrefix (h+1)).aemeasurable,
    sourceTrajectoryLaw_cylinders]
  have hC : MeasurableSet {p : PrefixData (h+1) | p 0 ∈ closedStepCone φ.val} :=
    (measurableSet_closedStepCone φ.val).preimage (measurable_pi_apply 0)
  rw [← hpre,← Measure.restrict_map (measurable_takePrefix (h+1)) hC,
    sourceTrajectoryLaw_cylinders]
  exact prefixMeasure_restrict_closed_root_cone h θ φ hθφ


/-- Forget only the stricter initial validity proof. The stored trajectory
and every complete finite side tree remain literal identical data. -/
def lowerSpine (θ φ : SpineType) (hθφ : θ.val ≤ φ.val) : Spine φ.val → Spine θ.val :=
  fun w => ⟨w.val,by
    intro n
    cases n with
    | zero =>
      have hh : ValidStep φ.val (w.val 0) := w.property 0
      exact ⟨hh.1,hh.2.1,lt_of_le_of_lt hθφ hh.2.2.1,hh.2.2.2⟩
    | succ n => exact w.property (n+1)⟩

theorem measurable_lowerSpine (θ φ : SpineType) (hθφ : θ.val ≤ φ.val) :
    Measurable (lowerSpine θ φ hθφ) := by
  unfold lowerSpine
  exact measurable_subtype_coe.subtype_mk

theorem source_lower_restriction (θ φ : SpineType) (hθφ : θ.val ≤ φ.val)
    (S : ClassicalSpineSource θ) (T : ClassicalSpineSource φ) :
    S.probability.restrict (Subtype.val ⁻¹' trajectoryCone φ.val) =
      coneFactor θ.val φ.val • T.probability.map (lowerSpine θ φ hθφ) := by
  have hemb : MeasurableEmbedding (Subtype.val : Spine θ.val → Trajectory) :=
    MeasurableEmbedding.subtype_coe (SourceConstruction.measurableSet_validTrajectory θ.val)
  apply hemb.map_injective
  have hmθ : Measurable (Subtype.val : Spine θ.val → Trajectory) := measurable_subtype_coe
  calc
    _ = (sourceTrajectoryLaw θ S).restrict (trajectoryCone φ.val) :=
      (Measure.restrict_map (μ := S.probability) hmθ (measurableSet_trajectoryCone φ.val)).symm
    _ = coneFactor θ.val φ.val • sourceTrajectoryLaw φ T :=
      sourceTrajectoryLaw_restrict_cone θ φ hθφ S T
    _ = _ := by
      rw [Measure.map_smul _ hmθ.aemeasurable,
        Measure.map_map hmθ (measurable_lowerSpine θ φ hθφ)]
      rfl

/-- Actual full side-tree source AC, including theta=0 and phi=pi/2. This
is not a claim about trajectories carrying an initial-angle coordinate. -/
theorem source_lower_absolutelyContinuous (θ φ : SpineType) (hθφ : θ.val ≤ φ.val)
    (S : ClassicalSpineSource θ) (T : ClassicalSpineSource φ) :
    T.probability.map (lowerSpine θ φ hθφ) ≪ S.probability := by
  have hr : S.probability.restrict (Subtype.val ⁻¹' trajectoryCone φ.val) ≪ S.probability :=
    Measure.absolutelyContinuous_restrict
  rw [source_lower_restriction θ φ hθφ S T] at hr
  exact (Measure.absolutelyContinuous_smul (coneFactor_pos θ φ).ne').trans hr


theorem source_lower_conditioning (θ φ : SpineType) (hθφ : θ.val ≤ φ.val)
    (S : ClassicalSpineSource θ) (T : ClassicalSpineSource φ) :
    (coneFactor θ.val φ.val)⁻¹ • S.probability.restrict (Subtype.val ⁻¹' trajectoryCone φ.val) =
      T.probability.map (lowerSpine θ φ hθφ) := by
  rw [source_lower_restriction θ φ hθφ S T,smul_smul,
    ENNReal.inv_mul_cancel (coneFactor_pos θ φ).ne' (by exact ENNReal.ofReal_ne_top),one_smul]

theorem source_root_cone_mass (θ φ : SpineType) (hθφ : θ.val ≤ φ.val)
    (S : ClassicalSpineSource θ) :
    S.probability (Subtype.val ⁻¹' trajectoryCone φ.val) = coneFactor θ.val φ.val := by
  obtain ⟨T⟩ := classical_spine_source_exists φ
  have he := congrArg (fun μ : Measure (Spine θ.val) => μ univ)
    (source_lower_restriction θ φ hθφ S T)
  rw [Measure.restrict_apply_univ,Measure.smul_apply,
    Measure.map_apply (measurable_lowerSpine θ φ hθφ) MeasurableSet.univ,preimage_univ] at he
  rw [show T.probability univ = 1 from T.isProbability.measure_univ,smul_eq_mul,mul_one] at he
  exact he

end WP.V5.Brownian.BC.RootCone
