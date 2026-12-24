import Papers.WP.Proof.Local.ConformalWitness.LoopSeparation.BoundarySeparation
import Papers.WP.Proof.Topology.Annulus.ClosedLoopClasses

/-! Literal original ClosedLoop representatives of the SAME actual embedded
handle circles. No ambient essentiality, positivity or cusp existence field. -/

noncomputable section
open Set Topology

namespace WP.V5.Local.ConformalWitness.LoopSeparation

open WP.External.ShortLoopStraighteningGeometry
open WP.External.ShortComplementaryRegionGeometry
open WP.Topology.CanonicalOrientableEuler WP.Topology.StandardOrientable
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.NonseparatingCurves
open WP.V5.Local.ConformalWitness.BasedLoops
open WP.V5.Local.ConformalWitness.ShortNetwork
open WP.Topology.SimpleLoopPrimitive

/-- Postcomposition by the actual inverse pair and original inclusion. -/
def handleLoop {X : Type} [TopologicalSpace X] (K : Set X)
    (E : PairModel K {p | p.val ∈ frontier K} 1 1) (f : ClosedLoop (Model 1 1)) :
    ClosedLoop X :=
  mapLoop ⟨fun q => ((handleHomeomorph K E).symm q).val,
    continuous_subtype_val.comp (handleHomeomorph K E).symm.continuous⟩ f

/-- Whole original circle parameters, not equality of images only. -/
theorem handleLoop_circleMap {X : Type} [TopologicalSpace X] (K : Set X)
    (E : PairModel K {p | p.val ∈ frontier K} 1 1) (f : ClosedLoop (Model 1 1)) :
    (handleLoop K E f).circleMap = handleCircle K E f.circleMap := by
  apply ContinuousMap.ext
  intro t
  induction t using Quot.ind with
  | _ s => rfl

theorem handleLoop_trace {X : Type} [TopologicalSpace X] (K : Set X)
    (E : PairModel K {p | p.val ∈ frontier K} 1 1) (f : ClosedLoop (Model 1 1)) :
    (handleLoop K E f).trace = range (handleCircle K E f.circleMap) := by
  rw [← circleMap_range_eq_trace, handleLoop_circleMap]

/-- Injectivity on the ACTUAL endpoint quotient gives the old literal
half-open-interval Simple, with the forbidden endpoint cases proved. -/
theorem simple_of_circleMap_injective {X : Type} [TopologicalSpace X]
    (f : ClosedLoop X) (hi : Function.Injective f.circleMap) : f.Simple := by
  intro s hs t ht he
  have heq : Quot.mk loopCircleEndpoint s = Quot.mk loopCircleEndpoint t := hi he
  rcases (loop_parameter_eq_iff s t).mp heq with heq | heq | heq
  · exact heq
  · have ht1 := congrArg Prod.snd heq
    have htf : t = 1 := ht1
    exact False.elim ((ne_of_lt ht.2) htf)
  · have hs1 := congrArg Prod.fst heq
    have hsf : s = 1 := hs1
    exact False.elim ((ne_of_lt hs.2) hsf)

theorem actual_handle_loopA_simple {X : Type} [TopologicalSpace X] (K : Set X)
    (E : PairModel K {p | p.val ∈ frontier K} 1 1) : (handleLoop K E loopA).Simple := by
  apply simple_of_circleMap_injective
  rw [handleLoop_circleMap]
  exact (handleCircle_isEmbedding K E _ loopA_isEmbedding).injective

theorem actual_handle_loopB_simple {X : Type} [TopologicalSpace X] (K : Set X)
    (E : PairModel K {p | p.val ∈ frontier K} 1 1) : (handleLoop K E loopB).Simple := by
  apply simple_of_circleMap_injective
  rw [handleLoop_circleMap]
  exact (handleCircle_isEmbedding K E _ loopB_isEmbedding).injective

/-- The actual loops' WHOLE complements are path connected and neither admits
any literal DiskBoundedBy or closed CuspEndBoundedBy realization. No trichotomy
producer or identification with positive homotopy length is assumed. -/
theorem actual_handle_loops_exclude_disk_cusp (Gamma : SurfaceGroup) :
    letI := nativeMetric Gamma
    ∀ (K : Set (OrbitSurface Gamma)) (_hK : IsCompact K)
      (E : PairModel K {p | p.val ∈ frontier K} 1 1),
      (handleLoop K E loopA).Simple ∧ (handleLoop K E loopB).Simple ∧
      IsPathConnected (handleLoop K E loopA).traceᶜ ∧
      IsPathConnected (handleLoop K E loopB).traceᶜ ∧
      (IsEmpty (DiskBoundedBy (handleLoop K E loopA)) ∧
        IsEmpty (CuspEndBoundedBy (handleLoop K E loopA))) ∧
      (IsEmpty (DiskBoundedBy (handleLoop K E loopB)) ∧
        IsEmpty (CuspEndBoundedBy (handleLoop K E loopB))) := by
  let := nativeMetric Gamma
  intro K _hK E
  have h := actual_two_handle_circles_nonseparating Gamma K _hK E
  have ha : IsPathConnected (handleLoop K E loopA).traceᶜ := by
    rw [handleLoop_trace]
    exact h.2.2.2.2.1
  have hb : IsPathConnected (handleLoop K E loopB).traceᶜ := by
    rw [handleLoop_trace]
    exact h.2.2.2.2.2
  exact ⟨actual_handle_loopA_simple K E, actual_handle_loopB_simple K E, ha, hb,
    no_disk_or_cusp_of_nonseparating _ ha, no_disk_or_cusp_of_nonseparating _ hb⟩

end WP.V5.Local.ConformalWitness.LoopSeparation
