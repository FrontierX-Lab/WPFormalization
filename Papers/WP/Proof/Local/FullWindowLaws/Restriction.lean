import Papers.WP.Proof.Local.FullWindowGroups.Equivalence
import Mathlib.MeasureTheory.Constructions.Projective

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set MeasureTheory
namespace WP.V5.Local.WindowLaw
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial WP.V5.Local.WindowGroup

def restrictConfiguration (s : Set PSL2) (q : Configuration PSL2) : Configuration PSL2 := by
  classical
  exact ⟨q.atoms.filter (· ∈ s)⟩

theorem restrictConfiguration_count (s : Set PSL2) (hs : MeasurableSet s)
    (q : Configuration PSL2) :
    (restrictConfiguration s q).countingMeasure = q.countingMeasure.restrict s := by
  rw [configuration_count_eq_restrict, configuration_count_eq_restrict,
    Measure.restrict_restrict hs]
  congr 1
  ext a
  simp [restrictConfiguration, and_comm]

theorem measurable_restrictConfiguration (s : Set PSL2) (hs : MeasurableSet s) :
    Measurable (restrictConfiguration s) := by
  apply measurable_comap_iff.mpr
  apply Measure.measurable_of_measurable_coe
  intro t ht
  simp_rw [Function.comp_apply,restrictConfiguration_count s hs,Measure.restrict_apply ht]
  exact (Measure.measurable_coe (ht.inter hs)).comp ExpectedProof.measurable_countingMeasure

theorem measurable_integer_window (n : ℕ) : MeasurableSet (window (n : ℝ)) :=
  (isClosed_le continuous_actual_displacement continuous_const).measurableSet

def finiteWindowRestriction (I : Finset ℕ) (q : Configuration PSL2) :
    I → Configuration PSL2 := fun i => restrictConfiguration (window (i.val : ℝ)) q

theorem measurable_finiteWindowRestriction (I : Finset ℕ) :
    Measurable (finiteWindowRestriction I) :=
  Measurable.of_eval fun i => measurable_restrictConfiguration _ (measurable_integer_window i.val)

theorem smaller_window_eq_restriction (W : ValidWindows) {i n : ℕ} (hin : i ≤ n) :
    W.val i = restrictConfiguration (window (i : ℝ)) (W.val n) := by
  classical
  have he : (W.val i).atoms = (restrictConfiguration (window (i : ℝ)) (W.val n)).atoms := by
    apply Finset.ext
    intro a
    change a ∈ (W.val i).atoms ↔ a ∈ (W.val n).atoms.filter (· ∈ window (i : ℝ))
    rw [Finset.mem_filter]
    exact W.property.restriction i n hin a
  exact congrArg Configuration.mk he

theorem joint_window_eq_restriction (I : Finset ℕ) (n : ℕ) (hIn : ∀ i ∈ I, i ≤ n) :
    (fun W : ValidWindows => I.restrict W.val) =
      finiteWindowRestriction I ∘ (fun W : ValidWindows => W.val n) := by
  funext W i
  exact smaller_window_eq_restriction W (hIn i.val i.property)

end WP.V5.Local.WindowLaw
