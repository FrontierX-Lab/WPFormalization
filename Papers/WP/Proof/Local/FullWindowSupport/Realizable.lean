import Papers.WP.Proof.Local.FullWindowSupport.Detection

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set Topology MeasureTheory
namespace WP.V5.Local.WindowSupport
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial WP.V5.Local.WindowGroup
open WP.V5.Local.WindowLaw WP.V5.Local.BallBorel

/-- The finite configuration's OWN algebraic generated group is discrete,
torsion-free and has exactly this full window. No independent group is data. -/
def RealizableAt (N : ℕ) (q : Configuration PSL2) : Prop :=
  ∃ h : ValidGenerated q, actualFullWindow (generatedSurface ⟨q,h⟩) N = q

theorem measurableSet_realizableAt (N : ℕ) :
    MeasurableSet {q : Configuration PSL2 | RealizableAt N q} := by
  let := WP.V5.Local.BallBorel.ClassicalTopology.secondCountableSubgroupState
  let E : Set GoodConfiguration := {q | actualFullWindow (generatedSurface q) N=q.val}
  have hE : MeasurableSet E := measurableSet_configuration_eq
    ((measurable_actual_full_window N).comp measurable_generatedSurface) measurable_subtype_coe
  have he : {q : Configuration PSL2 | RealizableAt N q} = Subtype.val '' E := by
    ext q
    constructor
    · rintro ⟨h,hh⟩
      exact ⟨⟨q,h⟩,hh,rfl⟩
    · rintro ⟨q,hq,rfl⟩
      exact ⟨q.property,hq⟩
  rw [he]
  exact (MeasurableEmbedding.subtype_coe measurableSet_goodConfiguration).measurableSet_image' hE

theorem generated_full_window_le (Γ : SurfaceGroup) (N : ℕ) :
    generatedGroup (actualFullWindow Γ N) ≤ Γ.val.group :=
  (Subgroup.closure_le Γ.val.group).mpr fun a ha => ((mem_actualFullWindow Γ N a).mp ha).1

theorem actual_full_window_validGenerated (Γ : SurfaceGroup) (N : ℕ) :
    ValidGenerated (actualFullWindow Γ N) := by
  have hle := generated_full_window_le Γ N
  refine ⟨DiscreteTopology.of_subset (s := (Γ.val.group : Set PSL2)) Γ.property.1 hle,?_⟩
  intro a ha m hm hp
  let b : Γ.val.group := ⟨a,hle ha⟩
  have hb : b^m=1 := Subtype.ext hp
  exact congrArg Subtype.val (Γ.property.2 b m hm hb)

theorem actual_full_window_realizable (Γ : SurfaceGroup) (N : ℕ) :
    RealizableAt N (actualFullWindow Γ N) := by
  let q := actualFullWindow Γ N
  let h := actual_full_window_validGenerated Γ N
  refine ⟨h,?_⟩
  have he : (actualFullWindow (generatedSurface ⟨q,h⟩) N).atoms=q.atoms := by
    apply Finset.ext
    intro a
    rw [mem_actualFullWindow]
    change a ∈ generatedGroup q ∧ displacement a ≤ (N : ℝ) ↔ a ∈ q.atoms
    constructor
    · rintro ⟨ha,hd⟩
      exact (mem_actualFullWindow Γ N a).mpr ⟨generated_full_window_le Γ N ha,hd⟩
    · intro ha
      exact ⟨Subgroup.subset_closure ha,((mem_actualFullWindow Γ N a).mp ha).2⟩
  exact congrArg Configuration.mk he

theorem realizableAt_iff_actual_window (N : ℕ) (q : Configuration PSL2) :
    RealizableAt N q ↔ ∃ Γ : SurfaceGroup, actualFullWindow Γ N=q := by
  constructor
  · rintro ⟨h,hh⟩
    exact ⟨generatedSurface ⟨q,h⟩,hh⟩
  · rintro ⟨Γ,rfl⟩
    exact actual_full_window_realizable Γ N

end WP.V5.Local.WindowSupport
