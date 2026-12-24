import Papers.WP.Proof.Local.CoreSL.Reference
import Papers.WP.Proof.Geometry.CoherentSL.Restriction
import Papers.WP.Proof.Local.CosetUnfolding.SubgroupSurface

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.CoreSL
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.FullWordCut WP.V5.Local.SupportCosets WP.V5.Local.CosetUnfolding
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Stage1.CoherentLift
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.Geometry.HyperbolicModel

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W) (P : SupportingPieceClassics B hc)
  (l : SL2Lift (sourceDeck B.surface))

/-- The ACTUAL stabilizer condition on the original SL component is exactly
membership in the already independently fixed physical PSL reference H. -/
lemma reference_stabilizer_iff (s : SupportCluster B hc h W D) (a : l.group) :
    let := source_lift_discrete B.surface l
    let := source_lift_free B.surface l
    a ∈ FiniteCut.pieceStabilizer l.group (fullCutSL B hc h W D P l) (referencePoint B hc h W D P s) ↔
      l.equivalence a ∈ referenceStabilizer B hc h W D P s := by
  dsimp only
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  change (fun z : ℍ => (a : SL(2,ℝ)) • z) ''
      FiniteCut.cutComponent l.group (fullCutSL B hc h W D P l) (referencePoint B hc h W D P s) = _ ↔ _
  rw [reference_component_eq B hc h W D P l s]
  change (fun z : ℍ => (a : SL(2,ℝ)) • z) '' referenceLift B hc h W D P s = _ ↔
    (fun z : ℍ => (l.equivalence a : PSL2) • z) '' referenceLift B hc h W D P s = _
  simp_rw [lift_action (sourceDeck B.surface) l a]

/-- The reference inherits the SAME ambient real matrices and all their signs. -/
def referenceLiftSL (s : SupportCluster B hc h W D) :
    SL2Lift (subgroupPSL (sourceGroup B.surface h) (referenceStabilizer B hc h W D P s)) :=
  restrictLift l _ (subgroupPSL_le _ _)

/-- The raw physical subgroup underlying the inherited coherent reference lift
is EXACTLY the original SL cut-component subgroup, not a second spin choice. -/
lemma reference_group_eq (s : SupportCluster B hc h W D) :
    let := source_lift_discrete B.surface l
    let := source_lift_free B.surface l
    (referenceLiftSL B hc h W D P l s).group =
      FiniteCut.pieceGroup l.group (fullCutSL B hc h W D P l) (referencePoint B hc h W D P s) := by
  dsimp only
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  ext M
  constructor
  · rintro ⟨b,rfl⟩
    let a := l.equivalence.symm (Subgroup.inclusion (subgroupPSL_le _ _) b)
    apply Subgroup.mem_map.mpr
    refine ⟨a,(reference_stabilizer_iff B hc h W D P l s a).mpr ?_,rfl⟩
    dsimp only [a]
    rw [MulEquiv.apply_symm_apply]
    obtain ⟨c,hcH,hcb⟩ := Subgroup.mem_map.mp b.property
    have he : Subgroup.inclusion (subgroupPSL_le _ _) b = c := Subtype.ext hcb.symm
    exact he ▸ hcH
  · intro hM
    obtain ⟨a,ha,rfl⟩ := Subgroup.mem_map.mp hM
    have haH := (reference_stabilizer_iff B hc h W D P l s a).mp ha
    let b : subgroupPSL (sourceGroup B.surface h) (referenceStabilizer B hc h W D P s) :=
      ⟨l.equivalence a,Subgroup.mem_map.mpr ⟨l.equivalence a,haH,rfl⟩⟩
    refine ⟨b,?_⟩
    change (l.equivalence.symm (Subgroup.inclusion (subgroupPSL_le _ _) b) : SL(2,ℝ)) = (a : SL(2,ℝ))
    exact congrArg (fun c : l.group => (c : SL(2,ℝ))) (l.equivalence.symm_apply_apply a)

end WP.V5.Local.CoreSL
