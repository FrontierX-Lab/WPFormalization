import Papers.WP.Proof.Local.FullWindowGroups.Topology
import Papers.WP.Proof.Local.FiniteFactorial.CountingPower
import Papers.WP.Proof.Local.BallBorel.ClassicalTopology

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set Topology MeasureTheory TopologicalSpace
open scoped ENNReal BigOperators Classical
namespace WP.V5.Local.WindowGroup
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial

abbrev ValidWindows := {W : WindowSequence // FiniteWindowRelations W}

def stateMap (W : ValidWindows) : SubgroupState := reconstructedState W.val W.property

def surfaceMap (W : ValidWindows) : SurfaceGroup := reconstructedSurfaceGroup W.val W.property

theorem counting_zero_iff_disjoint (q : Configuration PSL2) (s : Set PSL2)
    (hs : MeasurableSet s) : q.countingMeasure s=0 ↔ Disjoint (q.atoms : Set PSL2) s := by
  rw [ExpectedProof.countingMeasure_apply q s hs,Finset.sum_eq_zero_iff]
  constructor
  · intro hz
    apply Set.disjoint_left.mpr
    intro a ha has
    have hh := hz (⟨a,ha⟩ : q.atoms) (Finset.mem_univ _)
    simp [has] at hh
  · intro hd a _
    have ha : a.val ∉ s := fun has => Set.disjoint_left.mp hd a.property has
    simp [ha]

theorem measurable_window_count (n : ℕ) (s : Set PSL2) (hs : MeasurableSet s) :
    Measurable (fun W : ValidWindows => (W.val n).countingMeasure s) := by
  have he : Measurable (fun W : ValidWindows => W.val n) :=
    (measurable_pi_apply n).comp measurable_subtype_coe
  exact (Measure.measurable_coe hs).comp
    (ExpectedProof.measurable_countingMeasure.comp he)

theorem measurable_preimage_miss (s : Set PSL2) (hs : MeasurableSet s) :
    MeasurableSet (stateMap ⁻¹' miss s) := by
  have he : stateMap ⁻¹' miss s =
      ⋂ n : ℕ, {W : ValidWindows | (W.val n).countingMeasure s=0} := by
    ext W
    simp only [mem_preimage,mem_iInter,mem_ofPred_eq]
    change Disjoint (windowCarrier W.val) s ↔ _
    simp_rw [counting_zero_iff_disjoint _ s hs]
    constructor
    · intro hd n
      apply Set.disjoint_left.mpr
      intro a ha has
      exact Set.disjoint_left.mp hd (show a ∈ windowCarrier W.val from ⟨n,ha⟩) has
    · intro hd
      apply Set.disjoint_left.mpr
      rintro a ⟨n,hn⟩ has
      exact Set.disjoint_left.mp (hd n) hn has
  rw [he]
  exact MeasurableSet.iInter fun n => (measurable_window_count n s hs) (measurableSet_singleton 0)

theorem measurable_preimage_hit (s : Set PSL2) (hs : MeasurableSet s) :
    MeasurableSet (stateMap ⁻¹' hit s) := by
  have he : stateMap ⁻¹' hit s = (stateMap ⁻¹' miss s)ᶜ := by
    ext W
    simp only [mem_preimage,hit,miss,mem_ofPred_eq,mem_compl_iff,
      Set.not_disjoint_iff_nonempty_inter]
  rw [he]
  exact (measurable_preimage_miss s hs).compl

/-- Actual Chabauty Borel map on the induced sigma-algebra of coherent
window sequences. No Borel-locus/standard-Borel instance is assumed. -/
theorem measurable_reconstructed_state : Measurable stateMap := by
  let := WP.V5.Local.BallBorel.ClassicalTopology.secondCountableSubgroupState
  have hb : (inferInstance : MeasurableSpace SubgroupState) =
      MeasurableSpace.generateFrom chabautySubbasis := borel_eq_generateFrom_of_subbasis rfl
  let mSource : MeasurableSpace ValidWindows := inferInstance
  have hm : @Measurable ValidWindows SubgroupState mSource
      (MeasurableSpace.generateFrom chabautySubbasis) stateMap := by
    apply measurable_generateFrom
    rintro S (⟨U,hU,rfl⟩ | ⟨K,hK,rfl⟩)
    · exact measurable_preimage_hit U hU.measurableSet
    · exact measurable_preimage_miss K hK.isClosed.measurableSet
  exact Eq.mp (congrArg (fun m : MeasurableSpace SubgroupState =>
    @Measurable ValidWindows SubgroupState mSource m stateMap) hb.symm) hm

theorem measurable_reconstructed_surface : Measurable surfaceMap :=
  measurable_reconstructed_state.subtype_mk

end WP.V5.Local.WindowGroup
