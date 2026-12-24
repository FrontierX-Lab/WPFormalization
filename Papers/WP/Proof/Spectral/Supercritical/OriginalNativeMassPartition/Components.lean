import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.ComponentImages
import Papers.WP.Proof.Topology.ActualFiniteCutSideCatalogEquivalence

/-! ANY given genuine same-image chamber family has the exact original
component labels, bijectively. This uses actual component topology and the
same source isometry, not a genus/area/metric identification assumption. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Stage1.OriginalNativeMassPartition
open Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut GlobalFactory
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}{H:HyperbolicCurveGeometry.{u,v,w} G}
    (A:AmbientRealization H)(T:MulticurveTopology.{u,v,w,z} G H)(AC:AmbientCurveCompatibility A T)
    {g n k:ℕ}(o:T.Orbit g n k)(X:G.Moduli g n (fun _=>0))
    (kappa:Fin k→ H.Primitive g n X)(ho:T.orbitMem o X kappa)
    (l:SL2Lift (sourceDeck (A.model g n X).surface))
local notation "B"=>A.model g n X
local notation "hc"=>AC.complete_domain g n X
local instance originalPartitionDiscrete : DiscreteTopology l.group:=source_lift_discrete (B).surface l
local instance originalPartitionFree : IsCancelSMul l.group ℍ:=source_lift_free (B).surface l
local notation "F"=>cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X kappa)

theorem original_native_components_bijective (C:CutComponentRealization A T o X kappa ho)
    (p:Fin (T.cut o).components→ℍ)(hp:∀c,p c∈cutOpen l.group F)
    (hY:∀c,sourceImage B hc l F (p c)=(C.piece c).point '' intrinsicInterior (C.piece c).model):
    Function.Bijective (fun c=>MarkedCut.factoryVertex l.group F (p c) (hp c)):=by
  let E:=sourceIsometry (B).surface hc l
  constructor
  · intro c d hcd
    change MarkedCut.factoryVertex l.group F (p c) (hp c)=
      MarkedCut.factoryVertex l.group F (p d) (hp d) at hcd
    have he:sourceImage B hc l F (p c)=sourceImage B hc l F (p d):=by
      dsimp only [sourceImage]
      rw [MarkedCut.factory_image_eq l.group F (p c) (hp c),
        MarkedCut.factory_image_eq l.group F (p d) (hp d),hcd]
    have hmem:(B).surface.project (p c)∈sourceImage B hc l F (p c):=by
      rw [sourceImage_eq]
      exact ⟨p c,mem_cutComponent l.group F (p c) (hp c),rfl⟩
    have hmemd:(B).surface.project (p c)∈sourceImage B hc l F (p d):=he ▸ hmem
    rw [hY c,C.image_eq] at hmem
    rw [hY d,C.image_eq] at hmemd
    exact hmem.choose_spec.symm.trans hmemd.choose_spec
  · intro v
    let w:=GlobalFactory.lift l.group F v
    have hw:w∈cutOpen l.group F:=GlobalFactory.lift_mem l.group F v
    have hcut:(B).surface.project w∈cutComplement A kappa:=
      (physicalCutOpen_iff A T AC X kappa l w).mp hw
    let c:=C.componentEquiv (ConnectedComponents.mk ⟨(B).surface.project w,hcut⟩)
    have hmem:(B).surface.project w∈sourceImage B hc l F (p c):=by
      rw [hY c,C.image_eq]
      exact ⟨hcut,rfl⟩
    have hproj:E (OrbitSurface.projection l.group w)=(B).surface.project w:=
      sourceIsometry_projection (B).surface hc l w
    have hnative:OrbitSurface.projection l.group w∈ambientComponentImage l.group F (p c):=by
      obtain ⟨q,hq,heq⟩:=hmem
      have hqeq:q=OrbitSurface.projection l.group w:=E.injective (heq.trans hproj.symm)
      exact hqeq ▸ hq
    have hfactory:OrbitSurface.projection l.group w∈
        componentImage l.group F (MarkedCut.factoryVertex l.group F (p c) (hp c)):=by
      rwa [←MarkedCut.factory_image_eq l.group F (p c) (hp c)]
    have hcomp:ConnectedComponents.mk (⟨OrbitSurface.projection l.group w,hw⟩:complement l.group F)=
        MarkedCut.factoryVertex l.group F (p c) (hp c):=
      (componentImage_iff l.group F _ _).mp hfactory
    refine ⟨c,hcomp.symm.trans ?_⟩
    exact GlobalFactory.lift_component l.group F v

/-- The chosen caller family itself determines the genuine equivalence;
no separately chosen native family is substituted downstream. -/
def originalNativeComponentsEquiv (C:CutComponentRealization A T o X kappa ho)
    (p:Fin (T.cut o).components→ℍ)(hp:∀c,p c∈cutOpen l.group F)
    (hY:∀c,sourceImage B hc l F (p c)=(C.piece c).point '' intrinsicInterior (C.piece c).model):
    Fin (T.cut o).components≃Components l.group F:=
  Equiv.ofBijective _ (original_native_components_bijective A T AC o X kappa ho l C p hp hY)

end WP.V5.Stage1.OriginalNativeMassPartition
