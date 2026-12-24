import Papers.WP.Proof.Spectral.Joint.MeasurableCore
import Papers.WP.Proof.Spectral.Joint.MeasurableCoreCover
import Papers.WP.Proof.Spectral.Joint.MeasurableCoreContinuity
import Papers.WP.Proof.Spectral.Joint.MeasurableCorePeriodGram

/-! A simultaneous countable graph core for the original varying Laplacians. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Task2.CriticalMoving.Joint

open WP.Geometry.HyperbolicModel WP.V5.Local.Representation
open WP.V5.Stage1.CriticalTrials ActualOperator

namespace TestPlane

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The plane tests are independent of the group. Only periodization changes. -/
def samples (i : ℕ) : ActualOperator.H Γ × ActualOperator.H Γ :=
  descend Γ (TopologicalSpace.denseSeq (Pair i.unpair.1) i.unpair.2)

private theorem in_range {E : Type*} (Y : ℕ → ℕ → E) (n k : ℕ) :
    Y n k ∈ range (fun i : ℕ => Y i.unpair.1 i.unpair.2) :=
  ⟨Nat.pair n k, by simp⟩

theorem samples_dense [IsFiniteMeasure (ActualPDE.surfaceArea Γ)] :
    closure (range (samples Γ)) = (↑(closedDifferentialGraph Γ) : Set _) := by
  change closure (range (samples Γ)) = closure
    (↑(compactCoreGraph Γ) : Set (ActualOperator.H Γ × ActualOperator.H Γ))
  apply Subset.antisymm
  · apply closure_mono
    rintro _ ⟨i, rfl⟩
    exact (compactCoreGraph_mem_iff Γ _).mpr (descend_mem Γ _)
  apply closure_minimal _ isClosed_closure
  intro x hx
  obtain ⟨N, p, rfl⟩ := graph_covered Γ x hx
  have h := TopologicalSpace.denseRange_denseSeq (Pair N) p
  apply closure_mono _ (mem_closure_image (continuous_descend Γ).continuousAt h)
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  exact in_range (fun n i => descend Γ (TopologicalSpace.denseSeq (Pair n) i)) N j

variable {Ω : Type*} [MeasurableSpace Ω] {group : Ω → SurfaceGroup}

private theorem gram_descend (F : LiftedFamily group) (h : Measurable group)
    {N M : ℕ} (p : Pair N) (q : Pair M) (a b : Bool) :
    Measurable (fun X =>
      inner ℂ (if a then (descend (F.lift X).group p).1 else (descend (F.lift X).group p).2)
        (if b then (descend (F.lift X).group q).1 else (descend (F.lift X).group q).2)) := by
  cases a <;> cases b
  · exact measurable_gram h F.lift p.val.2 q.val.2 p.property.2.1 q.property.2.1
  · exact measurable_gram h F.lift p.val.2 q.val.1 p.property.2.1 q.property.1
  · exact measurable_gram h F.lift p.val.1 q.val.2 p.property.1 q.property.2.1
  · exact measurable_gram h F.lift p.val.1 q.val.1 p.property.1 q.property.1

end TestPlane

open TestPlane

/-- The original measurable deck subgroup suffices. No common resolvent
trivialization or Borel choice of bases on the surfaces is required. -/
def liftedMeasurableCore {Ω : Type*} [MeasurableSpace Ω] {group : Ω → SurfaceGroup}
    (F : LiftedFamily group) (h : Measurable group) : MeasurableCore F where
  sample X := samples (F.lift X).group
  closure_eq X := samples_dense (F.lift X).group
  gram i j a b := gram_descend F h (TopologicalSpace.denseSeq (Pair i.unpair.1) i.unpair.2)
    (TopologicalSpace.denseSeq (Pair j.unpair.1) j.unpair.2) a b

end WP.V5.Task2.CriticalMoving.Joint
