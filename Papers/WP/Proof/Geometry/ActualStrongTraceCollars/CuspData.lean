import Papers.WP.Proof.Geometry.ActualStrongTraceCollars.TracePartition
import Papers.WP.Proof.Geometry.ActualSupportFilling.TopologicalEnds

/-! OWN proper cusp-tail producer from the EXACT adopted relative model.
No abstract open cylinder is promoted to a cusp. The actual CLOSED closure
and full zero-circle image supply every CuspEndBoundedBy field. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.StrongTrace
open Set WP.External.ShortLoopStraighteningGeometry
open WP.External.ShortComplementaryRegionGeometry WP.V5.Stage1.SupportRelativeCandidate
open WP.Critical.PantsCluster

/-- The literal endpoint-quotient loop of a given genuine circle map. -/
def circleLoop {X : Type*} [TopologicalSpace X] (g : C(LoopCircle,X)) : ClosedLoop X where
  map := ⟨fun t => g (Quot.mk loopCircleEndpoint t),g.continuous.comp continuous_quot_mk⟩
  closed := congrArg g (Quot.sound ⟨rfl,rfl⟩)

theorem circleLoop_circleMap {X : Type*} [TopologicalSpace X]
    (g : C(LoopCircle,X)) (z : LoopCircle) : (circleLoop g).circleMap z = g z := by
  induction z using Quot.ind with
  | _ t => rfl

/-- Proper closed cusp data ON the actual complementary closure, with its
same entire attaching circle and an EXACT range equality. -/
theorem relativeCusp_proper_data {X : Type} [MetricSpace X]
    (U V A : Set X) (hU : closure (interior U) = U) (hV : IsOpen V)
    (hVU : V ⊆ Uᶜ) (hAU : A ⊆ U) (h : RelativeCusp V A) :
    ∃ f : ClosedLoop X, ∃ E : CuspEndBoundedBy f,
      f.trace = A ∧ Set.range E.map = closure V := by
  obtain ⟨e,hpos,hzero⟩ := h
  let g : C(LoopCircle,X) := ⟨fun z => (e (z,⟨0,by simp⟩)).val,
    continuous_subtype_val.comp (e.continuous.comp (by fun_prop))⟩
  let f := circleLoop g
  have hf : f.trace = A := by
    rw [← loop_circleMap_range_eq_trace]
    change Set.range (circleLoop g).circleMap = A
    calc
      _ = Set.range g := by
        congr 1
        funext z
        exact circleLoop_circleMap g z
      _ = A := hzero
  let E := SupportFilling.cuspEnd_of_closed_relative_collar f U V hU hV hVU
    (hf ▸ hAU) e hpos (fun z => (circleLoop_circleMap g z).symm)
  refine ⟨f,E,hf,?_⟩
  change Set.range (fun z => (e z).val) = closure V
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    exact (e q).property
  · intro hp
    exact ⟨e.symm ⟨p,hp⟩,congrArg Subtype.val (e.apply_symm_apply ⟨p,hp⟩)⟩

end WP.V5.Stage1.StrongTrace
