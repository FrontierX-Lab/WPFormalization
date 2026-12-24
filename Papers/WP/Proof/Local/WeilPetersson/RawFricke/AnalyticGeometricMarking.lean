import Papers.WP.Proof.Local.WeilPetersson.RawFricke.RepresentationTopology
import Papers.WP.Proof.Geometry.HyperbolicCyclicCoordinates
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-! The original geometric marking is the projection of a closed
joint forward-and-inverse isotopy relation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Topology Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation

private abbrev Plane := ℝ × ℝ
private abbrev PlaneMotion := C(IsotopyTime × Plane, Plane)
private abbrev PlanePaths := PlaneMotion × PlaneMotion

private def coord : ℍ ≃ₜ Plane :=
  WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates.planeCoordinates

private def atZero : IsotopyTime := ⟨0, by norm_num⟩
private def atOne : IsotopyTime := ⟨1, by norm_num⟩

variable (R : CofiniteSurfaceGroup)

private def IsMarkingPath (x : Representation R × PlanePaths) : Prop :=
  (∀ t : IsotopyTime, ∀ z : Plane, x.2.2 (t, x.2.1 (t,z)) = z) ∧
  (∀ t : IsotopyTime, ∀ z : Plane, x.2.1 (t, x.2.2 (t,z)) = z) ∧
  (∀ z : Plane, x.2.1 (atZero,z) = z) ∧
  ∀ (a : Deck R.val) (z : ℍ),
    x.2.1 (atOne,coord ((a : PSL2) • z)) =
      coord (x.1.hom a • coord.symm (x.2.1 (atOne,coord z)))

private theorem isClosed_markingPath :
    IsClosed {x : Representation R × PlanePaths | IsMarkingPath R x} := by
  unfold IsMarkingPath
  simp only [ofPred_and, ofPred_forall]
  refine (isClosed_iInter fun t => isClosed_iInter fun z => isClosed_eq ?_ continuous_const).inter
    ((isClosed_iInter fun t => isClosed_iInter fun z => isClosed_eq ?_ continuous_const).inter
      ((isClosed_iInter fun z => isClosed_eq ?_ continuous_const).inter
        (isClosed_iInter fun a => isClosed_iInter fun z => isClosed_eq ?_ ?_)))
  · fun_prop
  · fun_prop
  · fun_prop
  · fun_prop
  · have ha := (continuous_representation_evaluation R a).comp
      (continuous_fst : Continuous (Prod.fst : Representation R × PlanePaths → Representation R))
    have he : Continuous (fun x : Representation R × PlanePaths => x.2.1 (atOne,coord z)) := by
      fun_prop
    exact coord.continuous.comp (ha.smul (coord.symm.continuous.comp he))

private theorem geometricMarking_iff_exists_markingPath (rho : Representation R) :
    HasGeometricMarking R rho ↔ ∃ w : PlanePaths, IsMarkingPath R (rho,w) := by
  constructor
  · rintro ⟨H,⟨F,hF0,hF1,hF,hFi⟩,hH⟩
    let U : PlaneMotion := ⟨fun p => coord (F p.1 (coord.symm p.2)),
      coord.continuous.comp (hF.comp (continuous_fst.prodMk (coord.symm.continuous.comp continuous_snd)))⟩
    let V : PlaneMotion := ⟨fun p => coord ((F p.1).symm (coord.symm p.2)),
      coord.continuous.comp (hFi.comp (continuous_fst.prodMk (coord.symm.continuous.comp continuous_snd)))⟩
    refine ⟨(U,V),?_,?_,?_,?_⟩
    · intro t z
      change coord ((F t).symm (coord.symm (coord (F t (coord.symm z))))) = z
      rw [coord.symm_apply_apply,(F t).symm_apply_apply,coord.apply_symm_apply]
    · intro t z
      change coord (F t (coord.symm (coord ((F t).symm (coord.symm z))))) = z
      rw [coord.symm_apply_apply,(F t).apply_symm_apply,coord.apply_symm_apply]
    · intro z
      change coord (F atZero (coord.symm z)) = z
      rw [show F atZero = Homeomorph.refl ℍ from hF0]
      exact coord.apply_symm_apply z
    · intro a z
      change coord (F atOne (coord.symm (coord ((a : PSL2) • z)))) =
        coord (rho.hom a • coord.symm (coord (F atOne (coord.symm (coord z)))))
      rw [coord.symm_apply_apply,coord.symm_apply_apply,coord.symm_apply_apply,show F atOne = H from hF1,hH]
  · rintro ⟨⟨U,V⟩,hVU,hUV,hZero,hEq⟩
    let F (t : IsotopyTime) : ℍ ≃ₜ ℍ := {
      toFun := fun z => coord.symm (U (t,coord z))
      invFun := fun z => coord.symm (V (t,coord z))
      left_inv := fun z => by
        change coord.symm (V (t,coord (coord.symm (U (t,coord z))))) = z
        rw [coord.apply_symm_apply,show V (t,U (t,coord z)) = coord z from hVU t _,coord.symm_apply_apply]
      right_inv := fun z => by
        change coord.symm (U (t,coord (coord.symm (V (t,coord z))))) = z
        rw [coord.apply_symm_apply,show U (t,V (t,coord z)) = coord z from hUV t _,coord.symm_apply_apply]
      continuous_toFun := coord.symm.continuous.comp (U.continuous.comp
        (continuous_const.prodMk coord.continuous))
      continuous_invFun := coord.symm.continuous.comp (V.continuous.comp
        (continuous_const.prodMk coord.continuous)) }
    refine ⟨F atOne,⟨F,?_,rfl,?_,?_⟩,?_⟩
    · apply Homeomorph.ext
      intro z
      change coord.symm (U (atZero,coord z)) = z
      rw [show U (atZero,coord z) = coord z from hZero _,coord.symm_apply_apply]
    · exact coord.symm.continuous.comp (U.continuous.comp
        (continuous_fst.prodMk (coord.continuous.comp continuous_snd)))
    · exact coord.symm.continuous.comp (V.continuous.comp
        (continuous_fst.prodMk (coord.continuous.comp continuous_snd)))
    · intro a z
      exact (congrArg coord.symm (hEq a z)).trans (coord.symm_apply_apply _)

/-- Existence of the original equivariant, orientation-compatible plane
marking is an analytic condition in the original representation topology. -/
theorem analyticSet_hasGeometricMarking :
    AnalyticSet {rho : Representation R | HasGeometricMarking R rho} := by
  let : PolishSpace (Representation R) := representation_polishSpace R
  let : PolishSpace PlaneMotion := inferInstance
  have hEq : {rho : Representation R | HasGeometricMarking R rho} =
      Prod.fst '' {x : Representation R × PlanePaths | IsMarkingPath R x} := by
    ext rho
    constructor
    · intro h
      obtain ⟨w,hw⟩ := (geometricMarking_iff_exists_markingPath R rho).mp h
      exact ⟨(rho,w),hw,rfl⟩
    · rintro ⟨⟨rho,w⟩,hw,rfl⟩
      exact (geometricMarking_iff_exists_markingPath R rho).mpr ⟨w,hw⟩
  rw [hEq]
  exact (isClosed_markingPath R).analyticSet.image_of_continuous continuous_fst

end WP.V5.Local.BorderedSource
