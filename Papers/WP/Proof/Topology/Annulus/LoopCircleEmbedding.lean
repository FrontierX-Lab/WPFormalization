import Papers.WP.Proof.Topology.Annulus.ClosedLoopClasses
import Papers.WP.Proof.Critical.ShortConfigurationBoundaryCycles
import Papers.WP.Proof.Topology.PlanarJordanBridge

noncomputable section
open Set Metric
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Topology.SimpleLoopPrimitive

variable {X : Type*} [TopologicalSpace X]

def normalizeEndpoint (t : unitInterval) : unitInterval := if t = 1 then 0 else t

lemma normalizeEndpoint_mem (t : unitInterval) : normalizeEndpoint t ∈ Ico (0:unitInterval) 1 := by
  by_cases ht : t = 1
  · simp [normalizeEndpoint,ht]
  · simp only [normalizeEndpoint,ht,ite_false,mem_Ico]
    exact ⟨t.property.1,lt_of_le_of_ne t.property.2 ht⟩

lemma map_normalizeEndpoint (f : ClosedLoop X) (t : unitInterval) :
    f.map (normalizeEndpoint t) = f.map t := by
  by_cases ht : t = 1
  · simp only [normalizeEndpoint,ht,ite_true]
    exact f.closed
  · simp [normalizeEndpoint,ht]

lemma quot_normalizeEndpoint (t : unitInterval) :
    Quot.mk loopCircleEndpoint (normalizeEndpoint t) = Quot.mk loopCircleEndpoint t := by
  by_cases ht : t = 1
  · subst t
    exact Quot.sound ⟨by simp [normalizeEndpoint],rfl⟩
  · simp [normalizeEndpoint,ht]

/-- Original Ico-injectivity is exactly enough for injectivity on the actual
endpoint quotient. No stronger parametrization regularity is required. -/
theorem circleMap_injective_of_simple (f : ClosedLoop X) (hf : f.Simple) :
    Function.Injective f.circleMap := by
  intro a b
  induction a using Quot.ind with | _ s =>
  induction b using Quot.ind with | _ t =>
  intro he
  have he' : f.map s = f.map t := he
  have hst : normalizeEndpoint s = normalizeEndpoint t :=
    hf (normalizeEndpoint_mem s) (normalizeEndpoint_mem t)
      ((map_normalizeEndpoint f s).trans (he'.trans (map_normalizeEndpoint f t).symm))
  rw [← quot_normalizeEndpoint s,← quot_normalizeEndpoint t,hst]

def circleDomain : LoopCircle ≃ₜ sphere (0:ℂ) 1 :=
  WP.Critical.ShortConfiguration.loopCircleHomeomorphAddCircle.trans
    (AddCircle.homeomorphCircle one_ne_zero)

lemma circleDomain_mk (t : unitInterval) :
    circleDomain (Quot.mk loopCircleEndpoint t) = WP.Topology.PlanarJordanBridge.circleParam t.val := by
  exact AddCircle.homeomorphCircle_apply one_ne_zero (t.val : AddCircle (1:ℝ))

/-- Actual unit-circle parametrization of an arbitrary original closed loop. -/
def sphereMap (f : ClosedLoop X) : C(sphere (0:ℂ) 1,X) :=
  f.circleMap.comp ⟨circleDomain.symm,circleDomain.symm.continuous⟩

lemma sphereMap_circleParam (f : ClosedLoop X) (t : unitInterval) :
    sphereMap f (WP.Topology.PlanarJordanBridge.circleParam t.val) = f.map t := by
  rw [← circleDomain_mk]
  change f.circleMap (circleDomain.symm (circleDomain (Quot.mk loopCircleEndpoint t))) = _
  exact congrArg f.circleMap (circleDomain.symm_apply_apply (Quot.mk loopCircleEndpoint t))

lemma sphereMap_injective (f : ClosedLoop X) (hf : f.Simple) : Function.Injective (sphereMap f) :=
  (circleMap_injective_of_simple f hf).comp circleDomain.symm.injective

end WP.Topology.SimpleLoopPrimitive
