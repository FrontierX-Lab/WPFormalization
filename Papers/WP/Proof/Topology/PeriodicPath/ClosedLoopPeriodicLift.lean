import Papers.WP.Proof.Topology.PeriodicPath.PeriodicPathInjective
import Papers.WP.Proof.External.ShortLoopStraighteningGeometry

noncomputable section
open Set WP.External.ShortLoopStraighteningGeometry

namespace WP.Topology.PeriodicPathLift

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The original project's exact `ClosedLoop.Simple` condition produces a
simple whole-line lift. Only the actual endpoint action and its absence of
nonzero periods are needed upstairs; no separate injectivity hypothesis is
placed on the segment or its extension. -/
theorem periodicExtension_injective_of_simple (T : X ≃ₜ X)
    (F : C(unitInterval, X)) (hF : F 1 = T (F 0))
    (q : X → Y) (hq : ∀ x, q (T x) = q x)
    (f : ClosedLoop Y) (hf : f.Simple) (hlift : ∀ t, q (F t) = f.map t)
    (hfree : ∀ n : ℤ, n ≠ 0 → ∀ x : X, (T ^ n) x ≠ x) :
    Function.Injective (periodicExtension T F hF) := by
  apply periodicExtension_injective T F hF q hq
  · intro s hs t ht he
    apply hf hs ht
    simpa only [hlift] using he
  · exact hfree

/-- The projection of the actual whole-line lift is exactly the trace of the
original `ClosedLoop`, including its identified endpoint. -/
theorem periodicExtension_original_trace (T : X ≃ₜ X)
    (F : C(unitInterval, X)) (hF : F 1 = T (F 0))
    (q : X → Y) (hq : ∀ x, q (T x) = q x)
    (f : ClosedLoop Y) (hlift : ∀ t, q (F t) = f.map t) :
    Set.range (fun t : ℝ => q (periodicExtension T F hF t)) = f.trace := by
  rw [periodicExtension_projected_range T F hF q hq]
  exact congrArg Set.range (funext hlift)

/-- Original disjoint closed-loop traces force disjoint entire real lifts.
This implication requires neither original loop to be simple. -/
theorem periodicExtensions_disjoint_of_original_traces
    (T U : X ≃ₜ X) (F H : C(unitInterval, X))
    (hF : F 1 = T (F 0)) (hH : H 1 = U (H 0)) (q : X → Y)
    (hqT : ∀ x, q (T x) = q x) (hqU : ∀ x, q (U x) = q x)
    (f g : ClosedLoop Y) (hFlift : ∀ t, q (F t) = f.map t)
    (hHlift : ∀ t, q (H t) = g.map t) (hd : Disjoint f.trace g.trace) :
    Disjoint (Set.range (periodicExtension T F hF))
      (Set.range (periodicExtension U H hH)) := by
  apply periodicExtension_disjoint_of_projected_traces T U F H hF hH q hqT hqU
  simpa only [hFlift, hHlift, ClosedLoop.trace] using hd

end WP.Topology.PeriodicPathLift
