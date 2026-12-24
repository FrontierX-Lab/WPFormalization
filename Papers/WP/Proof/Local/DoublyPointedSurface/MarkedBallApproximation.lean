import Papers.WP.Proof.Local.BallBorel.FiniteBallApproximation
import Papers.WP.Proof.Local.DoublyPointedSurface.MarkedBorelTarget
import Papers.WP.Proof.Local.FrameCosetBorel.States
import Papers.WP.Proof.Local.FrameCosetBorel.UniqueGraph
import Papers.WP.Proof.Local.QuotientClassBorel.Exhaustion
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! Borel evaluation of the original measured quotient with a unit atom at
its second marked point. The point is represented in the same Dirichlet
transversal and retained precisely when it lies in the closed ball. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal Topology

namespace WP.V5.Local.DoubleSurface
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.BallBorel
open WP.V5.Stage1.NativeQuotient WP.V5.MeasuredGeometry WP.V5.MeasuredGeometry.CompactProper
open WP.V5.MeasuredGeometry.CompactGlobal WP.V5.Local.QuotientClassBorel

private def dirichletRepresentative (p : SurfaceGroup × ℍ) : ℍ :=
  (exists_mem_nativeDirichletDomain p.1 p.2).choose

private theorem dirichletRepresentative_mem (p : SurfaceGroup × ℍ) :
    dirichletRepresentative p ∈ dirichletDomain p.1 :=
  (exists_mem_nativeDirichletDomain p.1 p.2).choose_spec.1

private theorem dirichletRepresentative_projection (p : SurfaceGroup × ℍ) :
    projection p.1 (dirichletRepresentative p) = projection p.1 p.2 :=
  (exists_mem_nativeDirichletDomain p.1 p.2).choose_spec.2

private theorem measurable_dirichletRepresentative : Measurable dirichletRepresentative := by
  let : StandardBorelSpace SurfaceGroup := FrameCoset.actual_surfaceGroup_standardBorel
  apply FrameCoset.measurable_of_borel_graph
  have hd : Measurable (fun p : (SurfaceGroup × ℍ) × ℍ => orbitDistance p.1.1 p.2 p.1.2) :=
    measurable_orbitDistance_of_measurable measurable_fst.fst measurable_snd measurable_fst.snd
  have hm : MeasurableSet {p : (SurfaceGroup × ℍ) × ℍ | p.2 ∈ dirichletDomain p.1.1} :=
    measurableSet_dirichletDomain_joint.preimage (measurable_fst.fst.prodMk measurable_snd)
  convert hm.inter (measurableSet_eq_fun hd measurable_const) using 1
  ext p
  change p.2 = dirichletRepresentative p.1 ↔
    p.2 ∈ dirichletDomain p.1.1 ∧ orbitDistance p.1.1 p.2 p.1.2 = 0
  change _ ↔ p.2 ∈ dirichletDomain p.1.1 ∧
    quotientDistance p.1.1 (projection p.1.1 p.2) (projection p.1.1 p.1.2) = 0
  rw [native_quotientDistance_eq_zero]
  constructor
  · rintro h
    rw [h]
    exact ⟨dirichletRepresentative_mem _, dirichletRepresentative_projection _⟩
  · rintro ⟨hp, he⟩
    apply dirichletDomain_injOn p.1.1 hp (dirichletRepresentative_mem _)
    exact he.trans (dirichletRepresentative_projection _).symm

private def markInUpstairsBall (r : ℝ≥0) (p : SurfaceGroup × ℍ) : Prop :=
  dirichletRepresentative p ∈ closedBall UpperHalfPlane.I (r : ℝ)

private theorem measurableSet_markInUpstairsBall (r : ℝ≥0) :
    MeasurableSet {p | markInUpstairsBall r p} :=
  measurable_dirichletRepresentative isClosed_closedBall.measurableSet

private def upstairsMark (r : ℝ≥0) (p : SurfaceGroup × ℍ) :
    closedBall UpperHalfPlane.I (r : ℝ) := by
  classical
  exact if h : markInUpstairsBall r p then ⟨dirichletRepresentative p,h⟩
    else ⟨UpperHalfPlane.I, mem_closedBall_self r.property⟩

private theorem measurable_upstairsMark (r : ℝ≥0) : Measurable (upstairsMark r) := by
  classical
  apply (MeasurableEmbedding.subtype_coe (s := closedBall UpperHalfPlane.I (r : ℝ))
    isClosed_closedBall.measurableSet).measurable_comp_iff.mp
  have he : (fun p => ((upstairsMark r p : closedBall UpperHalfPlane.I (r : ℝ)) : ℍ)) =
      Set.piecewise {p | markInUpstairsBall r p} dirichletRepresentative (fun _ => UpperHalfPlane.I) := by
    funext p
    by_cases hp : markInUpstairsBall r p <;> simp [upstairsMark, hp]
  change Measurable (fun p => ((upstairsMark r p : closedBall UpperHalfPlane.I (r : ℝ)) : ℍ))
  rw [he]
  exact measurable_dirichletRepresentative.piecewise (measurableSet_markInUpstairsBall r) measurable_const

private def upstairsMarkMass (r : ℝ≥0) (p : SurfaceGroup × ℍ) :
    Measure (closedBall UpperHalfPlane.I (r : ℝ)) := by
  classical
  exact if markInUpstairsBall r p then Measure.dirac (upstairsMark r p) else 0

private theorem measurable_upstairsMarkMass (r : ℝ≥0) : Measurable (upstairsMarkMass r) := by
  classical
  exact (Measure.measurable_dirac.comp (measurable_upstairsMark r)).piecewise
    (measurableSet_markInUpstairsBall r) measurable_const

private def markedBallArea (r : ℝ≥0) (p : SurfaceGroup × ℍ) :
    Measure (closedBall UpperHalfPlane.I (r : ℝ)) :=
  dirichletBallArea p.1 r + upstairsMarkMass r p

private theorem markedBallArea_finite (r : ℝ≥0) (p : SurfaceGroup × ℍ) :
    IsFiniteMeasure (markedBallArea r p) := by
  classical
  unfold markedBallArea upstairsMarkMass
  split <;> infer_instance

private theorem measurable_markedBallArea (r : ℝ≥0) : Measurable (markedBallArea r) :=
  ((measurable_dirichletBallArea r).comp measurable_fst).add (measurable_upstairsMarkMass r)

private theorem toCompactGHP_weightedMarkedBall (C : QuotientClassicalGeometry) (r : ℝ≥0)
    (p : SurfaceGroup × ℍ) :
    toCompactGHP (weightedQuotientBall C p.1 r (markedBallArea r p) (markedBallArea_finite r p)) =
      compactBallGHP (markedPointed C p.1 (root p.1) (projection p.1 p.2)) r := by
  classical
  let := metricSpaceFromSpecification p.1 (C.geometry p.1)
  let S := closedBall (root p.1) (r : ℝ)
  let f : closedBall UpperHalfPlane.I (r : ℝ) → S := projectClosedBall C p.1 r
  let v : S → OrbitSurface p.1 := Subtype.val
  let q := projection p.1 p.2
  have hS : MeasurableSet S := by
    change MeasurableSet (closedBall (root p.1) (r : ℝ))
    rw [native_closedBall_eq p.1 (C.geometry p.1) r]
    exact measurableSet_native_ambientClosedBall p.1 r
  have hf : Measurable f := measurable_projectClosedBall C p.1 r
  have hv : MeasurableEmbedding v := MeasurableEmbedding.subtype_coe hS
  have hin : markInUpstairsBall r p ↔ q ∈ S := by
    have he := preimage_ambientClosedBall_inter_dirichletDomain p.1 r
    have hm := dirichletRepresentative_mem p
    have hq : dirichletRepresentative p ∈ projection p.1 ⁻¹' ambientClosedBall p.1 r ∩ dirichletDomain p.1 ↔
        dirichletRepresentative p ∈ closedBall UpperHalfPlane.I (r : ℝ) ∩ dirichletDomain p.1 := by rw [he]
    change _ ↔ q ∈ closedBall (root p.1) (r : ℝ)
    rw [native_closedBall_eq p.1 (C.geometry p.1) r]
    simpa only [mem_inter_iff, mem_preimage, dirichletRepresentative_projection, hm, and_true,
      markInUpstairsBall, q] using hq.symm
  apply Quot.sound
  refine ⟨IsometryEquiv.refl _, rfl, ?_⟩
  change ((markedBallArea r p).map f).map id = (area p.1 + Measure.dirac q).comap v
  rw [Measure.map_id]
  apply hv.map_injective
  have hArea : (dirichletBallArea p.1 r).map f = (area p.1).comap v :=
    map_dirichletBallArea_projectClosedBall C p.1 r
  rw [map_comap_subtype_coe hS, markedBallArea, Measure.map_add _ _ hf,
    Measure.map_add _ _ hv.measurable, Measure.restrict_add, hArea]
  change (((area p.1).comap v).map v) + ((upstairsMarkMass r p).map f).map v =
    (area p.1).restrict S + (Measure.dirac q).restrict S
  rw [map_comap_subtype_coe hS]
  congr 1
  rw [restrict_dirac' hS]
  by_cases hm : markInUpstairsBall r p
  · have hq := hin.mp hm
    simp only [upstairsMarkMass, ite_eq_left hm, ite_eq_left hq, Measure.map_dirac' hf, Measure.map_dirac' hv.measurable]
    congr 1
    change projection p.1 (↑(upstairsMark r p)) = q
    simp only [upstairsMark, dite_eq_left hm, q, dirichletRepresentative_projection]
  · have hq : q ∉ S := fun h => hm (hin.mpr h)
    simp only [upstairsMarkMass, ite_eq_right hm, ite_eq_right hq, Measure.map_zero]

/-- Borel evaluation in the original proper-GHP space with the literal second mark. -/
theorem measurable_markedClass_proved : JointMarkedClassBorelTarget := by
  intro C
  let X (p : SurfaceGroup × ℍ) := markedPointed C p.1 (root p.1) (projection p.1 p.2)
  have hball (r : ℝ≥0) : Measurable (fun p : SurfaceGroup × ℍ => compactBallGHP (X p) r) := by
    have h := measurable_weightedQuotientBall C r Prod.fst measurable_fst (markedBallArea r)
      (measurable_markedBallArea r) (markedBallArea_finite r)
    simpa only [toCompactGHP_weightedMarkedBall, X] using h
  let : MetricSpace ProperGHP := properClassMetric
  apply measurable_of_tendsto_metrizable
    (f := fun n : ℕ => fun p => compactToProperClass (compactBallGHP (X p) (n : ℝ≥0)))
  · intro n
    exact measurable_compactToProperClass.comp (hball n)
  · rw [tendsto_pi_nhds]
    exact fun p => ballClass_toProper_tendsto (X p)

end WP.V5.Local.DoubleSurface
