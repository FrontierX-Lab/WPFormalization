import Papers.WP.Proof.Local.PreassignedCut.AssignedFactory
import Papers.WP.Proof.Geometry.ConnectedCutCarrier.SourceCut

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w z
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Stage1.LeafNeighborhood
open Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _=>0))
  (κ : Fin k→H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))
local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance componentImagesDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance componentImagesFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "E" => sourceIsometry (BorderedGeometry.surface (A.model g n X)) hc l
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X κ)

/-- Every original ACTUAL cut component has its genuine native chamber
presentation. The proof uses the two actual component partitions, without
any orientation, genus, core-coordinate or same-image premise. -/
theorem exists_original_component_native_image
    (C : CutComponentRealization A T o X κ hκ) (c : Fin (T.cut o).components) :
    ∃ (z : ℍ) (_hz : z∈cutOpen l.group F),
      sourceImage B hc l F z=(C.piece c).point '' intrinsicInterior (C.piece c).model := by
  let Y:=(C.piece c).point '' intrinsicInterior (C.piece c).model
  obtain ⟨p,hp⟩:=ConnectedComponents.surjective_coe (C.componentEquiv.symm c)
  have hpY : p.val∈Y := by
    change p.val∈(C.piece c).point '' intrinsicInterior (C.piece c).model
    rw [C.image_eq]
    exact ⟨p.property,by rw [hp,Equiv.apply_symm_apply]⟩
  obtain ⟨z,_hzD,hzp⟩:=(B).surface.surjective_on_domain p.val
  have hYCut : Y⊆cutComplement A κ := by
    intro q hq
    change q∈(C.piece c).point '' intrinsicInterior (C.piece c).model at hq
    rw [C.image_eq] at hq
    exact hq.choose
  have hz : z∈cutOpen l.group F :=
    (physicalCutOpen_iff A T AC X κ l z).mpr (hzp.symm ▸ p.property)
  refine ⟨z,hz,?_⟩
  let K : Set (OrbitSurface l.group):=(E) ⁻¹' Y
  have hK : IsPreconnected K :=
    (E).toHomeomorph.isPreconnected_preimage.mpr (C.piece c).image_connected
  have hKCut : K⊆GlobalFactory.complement l.group F := by
    intro q hq
    obtain ⟨w,rfl⟩:=OrbitSurface.projection_surjective l.group q
    exact (physicalCutOpen_iff A T AC X κ l w).mpr (hYCut hq)
  have hzK : OrbitSurface.projection l.group z∈K := by
    change (B).surface.project z∈Y
    rwa [hzp]
  have hsub:=ConnectedCut.preconnected_subset_ambientComponent l.group F z hz K hK hKCut hzK
  have hSY : sourceImage B hc l F z⊆Y := by
    have hne : (sourceImage B hc l F z).Nonempty :=
      ⟨(E) (OrbitSurface.projection l.group z),OrbitSurface.projection l.group z,
        ⟨z,mem_cutComponent l.group F z hz,rfl⟩,rfl⟩
    have hpre : IsPreconnected (sourceImage B hc l F z) :=
      (isPreconnected_connectedComponentIn.image _
        (OrbitSurface.continuous_projection l.group).continuousOn).image _ (E).continuous.continuousOn
    have hav : sourceImage B hc l F z⊆cutComplement A κ := by
      rw [sourceImage_eq]
      rintro _ ⟨w,hw,rfl⟩
      exact (physicalCutOpen_iff A T AC X κ l w).mp (cutComponent_subset l.group F z hw)
    obtain ⟨d,hd,_⟩:=WP.Critical.ShortConfiguration.cut_realization_unique_piece C _ hne hpre hav
    have hpS : p.val∈sourceImage B hc l F z := by
      rw [sourceImage_eq]
      exact ⟨z,mem_cutComponent l.group F z hz,hzp⟩
    have hdc : d=c := by
      have hpD:=hd hpS
      change p.val∈(C.piece c).point '' intrinsicInterior (C.piece c).model at hpY
      rw [C.image_eq] at hpD hpY
      exact hpD.choose_spec.symm.trans hpY.choose_spec
    change sourceImage B hc l F z⊆(C.piece c).point '' intrinsicInterior (C.piece c).model
    rwa [hdc] at hd
  apply Subset.antisymm hSY
  intro q hq
  obtain ⟨q₀,rfl⟩:=(E).surjective q
  exact ⟨q₀,hsub hq,rfl⟩

end WP.V5.Stage1.LeafNeighborhood
