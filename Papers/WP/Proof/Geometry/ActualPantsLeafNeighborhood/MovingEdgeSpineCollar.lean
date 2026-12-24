import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.SpineCollars
import Papers.WP.Proof.Critical.ShortConfigurationRecordingFrontierLoops
import Papers.WP.Proof.Topology.Annulus.CirclePrimitive
import Papers.WP.Proof.Topology.FiniteCyclicInterval

/-! Identify the actual boundary cycle seen from the open side of a spine. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace WP.V5.Stage1.LeafNeighborhood

open Set WP.Geometry.HyperbolicModel
open WP.V5.Stage1.SupportRelativeCandidate
open WP.Critical.ShortConfiguration WP.External.ShortLoopStraighteningGeometry
open WP.External.ShortRegularNeighborhoodGeometry WP.Topology.SimpleLoopPrimitive
open scoped UpperHalfPlane MatrixGroups

local notation "C₁" => AddCircle (1:ℝ)
local notation "C" => WP.Topology.FiniteCyclicInterval.classics

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Retraction on the actual spine collar carries any loop on one side to
its boundary cycle, with a possibly nontrivial circle parametrization. -/
theorem moving_edge_spine_collar_boundary_loop
    (N : EmbeddedNetwork.{0,0} (OrbitSurface Γ)) (D : NeighborhoodData N)
    (hD : NeighborhoodSpineCollars D) (f : ClosedLoop (OrbitSurface Γ))
    (hf : f.trace ⊆ D.region \ N.support) :
    ∃ c : D.rotation.BoundaryCycle N,
      ∃ (P : C(C₁, OrbitSurface Γ)) (p : ClosedLoop C₁),
        f.FreelyHomotopic (mapLoop P p) ∧
        mapLoop P standardAddLoop = NeighborhoodData.frontierLoop N D (cycleClosedLoop N D.rotation C c) := by
  obtain ⟨E,hE⟩ := hD
  let f₀ : C(unitInterval,{p : D.region | p.val ∉ N.support}) :=
    ⟨fun t => ⟨⟨f.map t,(hf (mem_range_self t)).1⟩,(hf (mem_range_self t)).2⟩,
      (f.map.continuous.subtype_mk _).subtype_mk _⟩
  let F : C(unitInterval, BoundaryWalkSpace N D.rotation × Ici (0:ℝ)) :=
    (⟨E.symm,E.symm.continuous⟩ : C(_, _)).comp f₀
  have hF : F 0 = F 1 := congrArg E.symm (Subtype.ext (Subtype.ext f.closed))
  let U : C(unitInterval, BoundaryWalkSpace N D.rotation) := ⟨fun t => (F t).1,continuous_fst.comp F.continuous⟩
  let c := boundaryWalkCycle N D.rotation (U 0)
  have hU (t : unitInterval) : boundaryWalkCycle N D.rotation (U t) = c := by
    let v := (boundaryWalkCycle N D.rotation).comp U
    exact (isPreconnected_range v.continuous).subsingleton (mem_range_self (f := v) t)
      (mem_range_self (f := v) 0)
  let e := loopCircleHomeomorphAddCircle.symm.trans (cycleCircleHomeomorph N D.rotation C c)
  let W : C(unitInterval, BoundaryCycleSpace N D.rotation c) :=
    ⟨fun t => ⟨U t,hU t⟩, U.continuous.subtype_mk _⟩
  let P : C(C₁,OrbitSurface Γ) :=
    ⟨fun x => (D.boundaryHomeo (e x).val).val.val,
      continuous_subtype_val.comp (continuous_subtype_val.comp
        (D.boundaryHomeo.continuous.comp (continuous_subtype_val.comp e.continuous)))⟩
  let p : ClosedLoop C₁ :=
    ⟨(⟨e.symm,e.symm.continuous⟩ : C(_, _)).comp W,
      congrArg e.symm (Subtype.ext (congrArg Prod.fst hF))⟩
  -- The collar product retains the entire radial path to zero.
  let shrink (t : unitInterval × unitInterval) : Ici (0:ℝ) :=
    ⟨(1-(t.1:ℝ)) * ((F t.2).2:ℝ),mul_nonneg (sub_nonneg.mpr t.1.property.2) (F t.2).2.property⟩
  have hshrink : Continuous shrink := by
    apply Continuous.subtype_mk
    change Continuous (fun t : unitInterval × unitInterval => (1-(t.1:ℝ))*((F t.2).2:ℝ))
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp (continuous_snd.comp (F.continuous.comp continuous_snd)))
  refine ⟨c,P,p,?_,?_⟩
  · refine ⟨{
      toFun := fun t => (E (U t.2,shrink t)).val.val
      continuous_toFun := continuous_subtype_val.comp (continuous_subtype_val.comp
        (E.continuous.comp ((U.continuous.comp continuous_snd).prodMk hshrink)))
      map_zero_left := ?_
      map_one_left := ?_
      prop' := ?_ }⟩
    · intro t
      have he : (U t,shrink (0,t)) = F t := Prod.ext rfl (Subtype.ext (by simp [shrink]))
      change (E (U t,shrink (0,t))).val.val = f.map t
      rw [he]
      exact congrArg (fun x : {p : D.region | p.val ∉ N.support} => x.val.val)
        (E.apply_symm_apply (f₀ t))
    · intro t
      have hr : shrink (1,t) = (⟨0,by simp⟩ : Ici (0:ℝ)) := Subtype.ext (by simp [shrink])
      change (E (U t,shrink (1,t))).val.val = (D.boundaryHomeo (e (e.symm (W t))).val).val.val
      rw [hr,e.apply_symm_apply]
      exact congrArg Subtype.val (hE (U t))
    · intro t
      have he : (U 0,shrink (t,0)) = (U 1,shrink (t,1)) := by
        have hU01 : U 0 = U 1 := congrArg Prod.fst hF
        refine Prod.ext hU01 (Subtype.ext ?_)
        change (1-(t:ℝ))*((F 0).2:ℝ) = (1-(t:ℝ))*((F 1).2:ℝ)
        rw [hF]
      exact congrArg (fun x => (E x).val.val) he
  · apply mapLoop_eq_of_pointwise standardAddLoop P
    intro t
    have he : loopCircleHomeomorphAddCircle (Quot.mk loopCircleEndpoint t) = ((t:ℝ) : C₁) :=
      loopCircleHomeomorphAddCircle_mk t
    change (D.boundaryHomeo (e ((t:ℝ) : C₁)).val).val.val =
      (D.boundaryHomeo (cycleCircleMap N D.rotation C c (Quot.mk loopCircleEndpoint t))).val.val
    rw [←he]
    have ht' := loopCircleHomeomorphAddCircle.symm_apply_apply (Quot.mk loopCircleEndpoint t)
    change (D.boundaryHomeo
      (cycleCircleHomeomorph N D.rotation C c
        (loopCircleHomeomorphAddCircle.symm (loopCircleHomeomorphAddCircle (Quot.mk loopCircleEndpoint t)))).val).val.val =
      (D.boundaryHomeo (cycleCircleMap N D.rotation C c (Quot.mk loopCircleEndpoint t))).val.val
    rw [ht']
    rfl

end WP.V5.Stage1.LeafNeighborhood
