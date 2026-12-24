import Papers.WP.Proof.Geometry.CarrierMonodromy.Components
import Papers.WP.Proof.Geometry.ActualFiniteCutComponents
import Papers.WP.Proof.Geometry.ActualCorePI1.SubgroupNaturality
import Papers.WP.Proof.Geometry.ActualCorePI1.HomotopyMaps

/-! An actual region embeds in the cover of its own monodromy image.
The lift projects to the same physical region and induces a surjection
onto the fundamental group of that cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

universe u
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.CarrierMonodromy

open WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CorePI1 WP.V5.Stage1.CarrierComponents

variable (S : QuotientSurface.{u}) (hc : S.domain = univ)
  (l : SL2Lift (sourceDeck S)) (K : Set S.Point) (z : ℍ) (hz : S.project z ∈ K)

local instance carrierCoverDiscrete1 : DiscreteTopology l.group := CoherentLift.source_lift_discrete S l
local instance carrierCoverFree1 : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free S l

/-- The same image deck subgroup, inside the literal SL(2,ℝ) group. -/
def carrierSubgroup : Subgroup SL(2,ℝ) :=
  (carrierDeckGroup S hc l K z hz).map l.group.subtype

theorem carrierSubgroup_le : carrierSubgroup S hc l K z hz ≤ l.group := by
  rintro a ⟨g,_,rfl⟩
  exact g.property

local notation "L" => carrierSubgroup S hc l K z hz
local notation "H" => carrierSubgroup_le S hc l K z hz
local instance carrierCoverDiscrete2 : DiscreteTopology L := SubgroupLoops.discrete_of_le L l.group H
local instance carrierCoverFree2 : IsCancelSMul L ℍ := SubgroupLoops.free_of_le L l.group H

include hc in
private theorem original_project_smul (g : l.group) (x : ℍ) : S.project (g • x) = S.project x := by
  rw [← CoherentLift.sourceIsometry_projection S hc l (g • x),
    OrbitSurface.projection_smul, CoherentLift.sourceIsometry_projection]

/-- In the path component of one actual carrier lift, equal source points
already agree modulo the image subgroup. -/
private theorem subgroup_projection_eq_of_source_eq {x y : ℍ}
    (hx : JoinedIn (S.project ⁻¹' K) z x) (hy : JoinedIn (S.project ⁻¹' K) z y)
    (he : S.project x = S.project y) :
    OrbitSurface.projection L x = OrbitSurface.projection L y := by
  have he' : OrbitSurface.projection l.group x = OrbitSurface.projection l.group y := by
    apply (CoherentLift.sourceIsometry S hc l).injective
    simpa only [CoherentLift.sourceIsometry_projection] using he
  obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff l.group x y).mp he'
  let F := hx.somePath
  let G := F.map (show Continuous (fun w : ℍ => g • w) from continuous_const.smul continuous_id)
  have hG : JoinedIn (S.project ⁻¹' K) (g • z) y := by
    refine ⟨G.cast rfl hg.symm,?_⟩
    intro t
    change S.project (g • F t) ∈ K
    rw [original_project_smul S hc l]
    exact hx.somePath_mem t
  have hgL : g ∈ carrierDeckGroup S hc l K z hz :=
    mem_carrierDeckGroup_of_joinedIn S hc l K z hz g (hy.trans hG.symm)
  exact (OrbitSurface.projection_eq_iff L x y).mpr ⟨⟨g,⟨g,hgL,rfl⟩⟩,hg⟩

/-- The lift uses the actual preimage path component of the basepoint.
Its projection to the original surface is the original inclusion. -/
theorem carrier_lift_to_own_subgroup [PathConnectedSpace K] [LocallyPathConnectedSpace K] :
    ∃ f : C(K, OrbitSurface L),
      ∃ h : f ⟨S.project z,hz⟩ = OrbitSurface.projection L z,
        (SubgroupLoops.inclusion L l.group H).comp f = carrierMap S hc l K ∧
        IsEmbedding f ∧ Function.Surjective (FundamentalGroup.mapOfEq f h) := by
  classical
  let Y := S.project ⁻¹' K
  let y₀ : Y := ⟨z,hz⟩
  let C := pathComponent y₀
  let p : Y → K := fun y => ⟨S.project y.val,y.property⟩
  have hCov : IsCoveringMap p := (CarrierComponents.source_projection_covering S hc l).restrictPreimage K
  let _ : LocallyPathConnectedSpace Y := locallyPathConnected_of_localHomeomorph hCov.isLocalHomeomorph
  have hC : IsOpen C := by
    simpa only [C,pathComponentIn_univ] using
      (locallyPathConnectedSpace_iff_isOpen_pathComponentIn.mp (inferInstance : LocallyPathConnectedSpace Y))
        y₀ univ isOpen_univ
  let q : C → K := fun x => p x.val
  have hqOpen : IsOpenMap q := hCov.isLocalHomeomorph.isOpenMap.comp hC.isOpenMap_subtype_val
  have hqCont : Continuous q := hCov.continuous.comp continuous_subtype_val
  have hqSurj : Function.Surjective q := by
    intro x
    let P := PathConnectedSpace.somePath (⟨S.project z,hz⟩ : K) x
    obtain ⟨F,hF,hF₀⟩ := hCov.exists_path_lifts P.toContinuousMap y₀ P.source
    let G : Path y₀ (F 1) := ⟨F,hF₀,rfl⟩
    exact ⟨⟨F 1,⟨G⟩⟩,(congrFun hF 1).trans P.target⟩
  have hq : IsQuotientMap q := hqOpen.isQuotientMap hqCont hqSurj
  let r : C → OrbitSurface L := fun y => OrbitSurface.projection L y.val.val
  have hr : Continuous r := (OrbitSurface.continuous_projection L).comp
    (continuous_subtype_val.comp continuous_subtype_val)
  have hJoined (x : C) : JoinedIn Y z x.val.val := by
    obtain ⟨P⟩ := x.property
    exact ⟨P.map continuous_subtype_val,fun t => (P t).property⟩
  have hrEq {x y : C} (hxy : q x = q y) : r x = r y :=
    subgroup_projection_eq_of_source_eq S hc l K z hz (hJoined x) (hJoined y)
      (congrArg (fun p : K => p.val) hxy)
  let f : K → OrbitSurface L := fun b => r (Classical.choose (hqSurj b))
  have hfr (x : C) : f (q x) = r x := hrEq (Classical.choose_spec (hqSurj (q x)))
  let F : C(K,OrbitSurface L) := ⟨f,hq.continuous_iff.mpr (by
    have he : f ∘ q = r := funext hfr
    rw [he]
    exact hr)⟩
  have hBase : F ⟨S.project z,hz⟩ = OrbitSurface.projection L z :=
    hfr (⟨y₀,⟨Path.refl y₀⟩⟩ : C)
  have hFactor : (SubgroupLoops.inclusion L l.group H).comp F = carrierMap S hc l K := by
    ext b
    obtain ⟨x,rfl⟩ := hqSurj b
    change SubgroupLoops.inclusion L l.group H (f (q x)) =
      (CoherentLift.sourceIsometry S hc l).symm (S.project x.val.val)
    rw [hfr]
    change OrbitSurface.projection l.group x.val.val = _
    apply (CoherentLift.sourceIsometry S hc l).injective
    simp only [CoherentLift.sourceIsometry_projection,IsometryEquiv.apply_symm_apply]
  have hEmbedding : IsEmbedding F := by
    apply IsEmbedding.of_comp F.continuous (SubgroupLoops.inclusion L l.group H).continuous
    change IsEmbedding ((SubgroupLoops.inclusion L l.group H).comp F)
    rw [hFactor]
    exact (CoherentLift.sourceIsometry S hc l).symm.toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal
  refine ⟨F,hBase,hFactor,hEmbedding,?_⟩
  intro b
  let a := (Loops.fundamentalGroupEquiv L z b).unop
  have ha : (a : SL(2,ℝ)) ∈ L := a.property
  obtain ⟨c,hc',he⟩ := Subgroup.mem_map.mp ha
  obtain ⟨γ,hγ⟩ := (mem_carrierDeckGroup S hc l K z hz c).mp hc'
  refine ⟨γ,?_⟩
  apply (Loops.fundamentalGroupEquiv L z).injective
  apply MulOpposite.unop_injective
  apply Subgroup.inclusion_injective H
  have hMaps : FundamentalGroup.mapOfEq (carrierMap S hc l K)
      (carrierMap_basepoint S hc l K z hz) =
      (FundamentalGroup.map (SubgroupLoops.inclusion L l.group H)
        (OrbitSurface.projection L z)).comp (FundamentalGroup.mapOfEq F hBase) := by
    simpa only [hFactor] using pi1_mapOfEq_comp F (SubgroupLoops.inclusion L l.group H) hBase
  change Loops.fundamentalGroupEquiv l.group z
    (FundamentalGroup.mapOfEq (carrierMap S hc l K) (carrierMap_basepoint S hc l K z hz) γ) = _ at hγ
  rw [hMaps] at hγ
  have hNat := subgroup_fundamentalGroupEquiv_natural L l.group H z
    (FundamentalGroup.mapOfEq F hBase γ)
  have hA : Subgroup.inclusion H a = c := Subtype.ext he.symm
  change Loops.fundamentalGroupEquiv l.group z
    (FundamentalGroup.map (SubgroupLoops.inclusion L l.group H)
      (OrbitSurface.projection L z) (FundamentalGroup.mapOfEq F hBase γ)) = _ at hγ
  rw [← hNat, hA]
  exact congrArg MulOpposite.unop hγ

/-- If the actual compact carrier avoids the retained physical traces, its
monodromy subgroup belongs to the same upstairs cut component. -/
theorem carrierSubgroup_le_pieceGroup
    (F : Finset (PrimitiveAxisBridge.Classes.Primitive l.group))
    (hAvoid : S.project ⁻¹' K ⊆ FiniteCut.cutOpen l.group F) :
    L ≤ FiniteCut.pieceGroup l.group F z := by
  rintro _ ⟨a,ha,rfl⟩
  have hPath := joinedIn_of_mem_carrierDeckGroup S hc l K z hz a ha
  let p := hPath.somePath
  have hIn : range p ⊆ FiniteCut.cutOpen l.group F := by
    rintro _ ⟨t,rfl⟩
    exact hAvoid (hPath.somePath_mem t)
  have haz : a • z ∈ FiniteCut.cutComponent l.group F z :=
    (isConnected_range p.continuous).isPreconnected.subset_connectedComponentIn ⟨0,p.source⟩
      hIn ⟨1,p.target⟩
  exact Subgroup.mem_map.mpr ⟨a, FiniteCut.mem_pieceStabilizer_of_point l.group F z a z
    (FiniteCut.mem_cutComponent l.group F z (hAvoid hz)) haz,rfl⟩

end WP.V5.Stage1.CarrierMonodromy
