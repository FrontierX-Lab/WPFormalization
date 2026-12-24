import Papers.WP.Proof.Local.ConformalWitness.BasedLoops.FiniteCollisionTests
import Papers.WP.Proof.Critical.ShortConfigurationBoundaryCycles

/-! The finite simplicity test gives a genuine embedded standard circle in
the SAME original quotient. Parameter tests retain the original root. -/

noncomputable section

open Set Topology
open scoped UpperHalfPlane

namespace WP.V5.Local.ConformalWitness.BasedLoops

open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.CompactTopology
open WP.External.ShortLoopStraighteningGeometry
open WP.Critical.ShortConfiguration

def circleMap (Gamma : SurfaceGroup) {a : PSL2} (ha : a ∈ Gamma.val.group) :
    C(LoopCircle, OrbitSurface Gamma) where
  toFun := Quot.lift (projectedSegment Gamma a) (by
    intro s t h
    obtain ⟨rfl, rfl⟩ := h
    exact projectedSegment_endpoints Gamma ha)
  continuous_toFun := continuous_quot_lift (by
    intro s t h
    obtain ⟨rfl, rfl⟩ := h
    exact projectedSegment_endpoints Gamma ha) (continuous_projectedSegment Gamma a)

theorem circleMap_parameter (Gamma : SurfaceGroup) {a : PSL2}
    (ha : a ∈ Gamma.val.group) (t : unitInterval) :
    circleMap Gamma ha (Quot.mk loopCircleEndpoint t) = projectedSegment Gamma a t := rfl

/-- Exact fibers of the existing standard endpoint circle, independently of
any surface map or any desired genus conclusion. -/
theorem loop_parameter_eq_iff (s t : unitInterval) :
    (Quot.mk loopCircleEndpoint s : LoopCircle) = Quot.mk loopCircleEndpoint t ↔
      (s, t) ∈ selfAllowed := by
  classical
  constructor
  · intro he
    let N : LoopCircle → unitInterval := Quot.lift
      (fun u : unitInterval => if u = 1 then 0 else u) (by
        intro u v h
        obtain ⟨rfl, rfl⟩ := h
        simp)
    have hn : (if s = 1 then (0 : unitInterval) else s) = (if t = 1 then 0 else t) :=
      congrArg N he
    by_cases hs : s = 1
    · by_cases ht : t = 1
      · exact Or.inl (hs.trans ht.symm)
      · simp only [ite_eq_left hs, ite_eq_right ht] at hn
        exact Or.inr (Or.inr (Prod.ext hs hn.symm))
    · by_cases ht : t = 1
      · simp only [ite_eq_right hs, ite_eq_left ht] at hn
        exact Or.inr (Or.inl (Prod.ext hn ht))
      · simp only [ite_eq_right hs, ite_eq_right ht] at hn
        exact Or.inl hn
  · rintro (h | h | h)
    · exact congrArg (Quot.mk loopCircleEndpoint) h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact Quot.sound ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact (Quot.sound ⟨rfl, rfl⟩).symm

theorem loop_parameter_root_iff (t : unitInterval) :
    (Quot.mk loopCircleEndpoint t : LoopCircle) = Quot.mk loopCircleEndpoint 0 ↔
      t = 0 ∨ t = 1 := by
  rw [loop_parameter_eq_iff]
  simp [selfAllowed, Prod.mk.injEq]

theorem circleMap_injective_iff (Gamma : SurfaceGroup) {a : PSL2}
    (ha : a ∈ Gamma.val.group) :
    Function.Injective (circleMap Gamma ha) ↔ parameterFibers Gamma selfAllowed a a := by
  constructor
  · intro hi s t he
    exact (loop_parameter_eq_iff s t).mp (hi he)
  · intro hf x y
    induction x using Quot.inductionOn with
    | h s =>
      induction y using Quot.inductionOn with
      | h t =>
        intro he
        exact (loop_parameter_eq_iff s t).mpr (hf s t he)

/-- No embedding result is assumed: compactness, native Hausdorff separation,
and the proved exact fibers construct the actual embedded circle. -/
theorem circleMap_isEmbedding_iff (Gamma : SurfaceGroup) {a : PSL2}
    (ha : a ∈ Gamma.val.group) :
    IsEmbedding (circleMap Gamma ha) ↔ parameterFibers Gamma selfAllowed a a := by
  let : T2Space (OrbitSurface Gamma) := native_t2Space Gamma
  constructor
  · intro h
    exact (circleMap_injective_iff Gamma ha).mp h.injective
  · intro h
    exact ((circleMap Gamma ha).continuous.isClosedEmbedding
      ((circleMap_injective_iff Gamma ha).mpr h)).isEmbedding

theorem circleMap_root (Gamma : SurfaceGroup) {a : PSL2} (ha : a ∈ Gamma.val.group) :
    circleMap Gamma ha (Quot.mk loopCircleEndpoint 0) = root Gamma := by
  simp only [circleMap_parameter, projectedSegment, segment_zero, root]

/-- The cross-fiber test states exact original root classes on the two
actual circles, including both endpoint representatives. -/
theorem circle_cross_fibers_iff (Gamma : SurfaceGroup) {a b : PSL2}
    (ha : a ∈ Gamma.val.group) (hb : b ∈ Gamma.val.group) :
    parameterFibers Gamma crossAllowed a b ↔
      ∀ x y : LoopCircle, circleMap Gamma ha x = circleMap Gamma hb y →
        x = Quot.mk loopCircleEndpoint 0 ∧ y = Quot.mk loopCircleEndpoint 0 := by
  constructor
  · intro hf x y
    induction x using Quot.inductionOn with
    | h s =>
      induction y using Quot.inductionOn with
      | h t =>
        intro he
        have h := hf s t he
        constructor
        · exact (loop_parameter_root_iff s).mpr (by simpa [crossAllowed] using h.1)
        · exact (loop_parameter_root_iff t).mpr (by simpa [crossAllowed] using h.2)
  · intro hf s t he
    obtain ⟨hs, ht⟩ := hf (Quot.mk loopCircleEndpoint s) (Quot.mk loopCircleEndpoint t) he
    exact ⟨by simpa using (loop_parameter_root_iff s).mp hs,
      by simpa using (loop_parameter_root_iff t).mp ht⟩

end WP.V5.Local.ConformalWitness.BasedLoops
