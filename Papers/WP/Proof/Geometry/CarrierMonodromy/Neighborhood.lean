import Papers.WP.Proof.Geometry.CarrierMonodromy.SubgroupCover
import Papers.WP.Proof.External.ShortRegularNeighborhoodGeometry

/-! The compact neighborhood obtained by compressing the original spine
retains precisely that spine's monodromy subgroup in the source surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

universe u
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.CarrierMonodromy

open WP.External.HyperbolicPacking WP.External.ShortRegularNeighborhoodGeometry
open WP.Critical.ShortConfiguration WP.Geometry.HyperbolicModel
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CarrierComponents

variable (S : QuotientSurface.{u}) (hc : S.domain = univ)
  (l : SL2Lift (sourceDeck S)) (N : EmbeddedNetwork.{u,0} S.Point) (D : NeighborhoodData N)
  (U : Set S.Point) (J : D.region ≃ₜ U)
  (hFix : ∀ x : D.region, x.val ∈ N.support → (J x).val = x.val)
  (z : ℍ) (hzN : S.project z ∈ N.support) (hzU : S.project z ∈ U)

local instance carrierNeighborhoodDiscrete1 : DiscreteTopology l.group := CoherentLift.source_lift_discrete S l
local instance carrierNeighborhoodFree1 : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free S l

include hFix in
/-- The relative deformation in `NeighborhoodData` preserves the original
lifted endpoints. Thus the compact image introduces no new monodromy. -/
theorem carrierDeckGroup_eq_spine_of_fixed_homeomorph :
    carrierDeckGroup S hc l U z hzU = carrierDeckGroup S hc l N.support z hzN := by
  have hNU : N.support ⊆ U := fun x hx => by
    let y : D.region := ⟨x,interior_subset (D.support_interior hx)⟩
    change y.val ∈ U
    rw [← hFix y hx]
    exact (J y).property
  ext a
  rw [mem_carrierDeckGroup_iff_joinedIn,mem_carrierDeckGroup_iff_joinedIn]
  constructor
  · intro hPath
    let P := hPath.somePath
    let x₀ : D.region := ⟨S.project z,interior_subset (D.support_interior hzN)⟩
    let cov := source_projection_covering S hc l
    let f : C(unitInterval,D.region) := ⟨fun t => J.symm ⟨S.project (P t),hPath.somePath_mem t⟩,
      J.symm.continuous.comp ((cov.continuous.comp P.continuous).subtype_mk _)⟩
    have hProj : S.project (a • z) = S.project z := by
      rw [← CoherentLift.sourceIsometry_projection S hc l (a • z),
        OrbitSurface.projection_smul,CoherentLift.sourceIsometry_projection]
    have hF₀ : f 0 = x₀ := by
      apply J.injective
      apply Subtype.ext
      change (J (J.symm _)).val = (J x₀).val
      rw [J.apply_symm_apply,hFix x₀ hzN]
      exact congrArg S.project P.source
    have hF₁ : f 1 = x₀ := by
      apply J.injective
      apply Subtype.ext
      change (J (J.symm _)).val = (J x₀).val
      rw [J.apply_symm_apply,hFix x₀ hzN]
      exact (congrArg S.project P.target).trans hProj
    obtain ⟨R⟩ := D.deformation
    let H : C(unitInterval × unitInterval,S.Point) := ⟨fun u => (J (R (u.1,f u.2))).val,
      continuous_subtype_val.comp (J.continuous.comp (R.continuous.comp
        (continuous_fst.prodMk (f.continuous.comp continuous_snd))))⟩
    have hZero (t : unitInterval) : H (0,t) = S.project (P t) := by
      change (J (R (0,f t))).val = _
      rw [R.apply_zero]
      exact congrArg Subtype.val (J.apply_symm_apply _)
    have hBase (t : unitInterval) : R (t,x₀) = x₀ := R.prop t x₀ hzN
    have hLeft (t : unitInterval) : H (t,0) = S.project z := by
      change (J (R (t,f 0))).val = _
      rw [hF₀,hBase,hFix x₀ hzN]
    have hRight (t : unitInterval) : H (t,1) = S.project (a • z) := by
      change (J (R (t,f 1))).val = _
      rw [hF₁,hBase,hFix x₀ hzN,hProj]
    have hSupport (t : unitInterval) : H (1,t) ∈ N.support := by
      change (J (R (1,f t))).val ∈ N.support
      rw [R.apply_one]
      let y := (setInclusion (D.support_interior.trans interior_subset)) (D.retract (f t))
      change (J y).val ∈ N.support
      rw [hFix y (D.retract (f t)).property]
      exact (D.retract (f t)).property
    let G := cov.liftHomotopy H P.toContinuousMap hZero
    have hG (t s : unitInterval) : S.project (G (t,s)) = H (t,s) :=
      congrFun (cov.liftHomotopy_lifts H P.toContinuousMap hZero) (t,s)
    have hG₀ (s : unitInterval) : G (0,s) = P s := cov.liftHomotopy_zero _ _ _ s
    have hL : (fun t : unitInterval => G (t,0)) = fun _ => z := by
      apply cov.eq_of_comp_eq (G.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
      · funext t
        exact (hG t 0).trans (hLeft t)
      · exact (hG₀ 0).trans P.source
    have hR : (fun t : unitInterval => G (t,1)) = fun _ => a • z := by
      apply cov.eq_of_comp_eq (G.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
      · funext t
        exact (hG t 1).trans (hRight t)
      · exact (hG₀ 1).trans P.target
    let Q : Path z (a • z) := ⟨⟨fun t => G (1,t),
      G.continuous.comp (continuous_const.prodMk continuous_id)⟩,congrFun hL 1,congrFun hR 1⟩
    refine ⟨Q,fun t => ?_⟩
    change S.project (G (1,t)) ∈ N.support
    rw [hG]
    exact hSupport t
  · intro h
    exact ⟨h.somePath,fun t => hNU (h.somePath_mem t)⟩

include hFix hzN in
/-- The whole compressed compact pair's cover inherits the established
finite rank bound from the actual graph, in the original SL matrices. -/
theorem carrierSubgroup_generators_of_fixed_homeomorph [PreconnectedSpace N.support] :
    ∃ t : Finset SL(2,ℝ), Subgroup.closure (t : Set SL(2,ℝ)) = carrierSubgroup S hc l U z hzU ∧
      t.card ≤ Nat.card N.Edge := by
  classical
  obtain ⟨s,hs,hCard⟩ := carrierDeckGroup_generators S hc l N z hzN
  refine ⟨s.image l.group.subtype,?_,Finset.card_image_le.trans hCard⟩
  unfold carrierSubgroup
  rw [carrierDeckGroup_eq_spine_of_fixed_homeomorph S hc l N D U J hFix z hzN hzU,
    Finset.coe_image,← MonoidHom.map_closure,hs]

end WP.V5.Stage1.CarrierMonodromy
