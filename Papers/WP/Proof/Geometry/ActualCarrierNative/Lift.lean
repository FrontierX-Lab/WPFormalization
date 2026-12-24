import Papers.WP.Proof.Geometry.ActualCarrierCore.GroupData
import Papers.WP.Proof.Geometry.CoherentSL.Restriction

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CarrierNative
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)

/-- The actual image group inherits the SAME original coherent lift. -/
def inheritedLift : SL2Lift (CarrierHull.carrierPSLGroup B hc l s z hz) :=
  CoherentLift.restrictLift l _ (CarrierHull.carrierPSLGroup_le_sourceDeck B hc l s z hz)

theorem inheritedLift_group_le : (inheritedLift B hc l s z hz).group ≤ l.group :=
  CoherentLift.restrictLift_group_le l _ _

/-- Its matrix subgroup is exactly the actual monodromy subgroup included
in the ORIGINAL matrix group, not a raw PSL preimage or a new lift choice. -/
theorem inheritedLift_group_eq : (inheritedLift B hc l s z hz).group =
    (CarrierMonodromy.carrierDeckGroup B.surface hc l (carrier B s) z hz).map l.group.subtype := by
  ext A
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨g, hg, he⟩ := a.property
    refine ⟨g, hg, ?_⟩
    apply congrArg Subtype.val
    apply l.equivalence.injective
    change l.equivalence g = l.equivalence (l.equivalence.symm _)
    rw [l.equivalence.apply_symm_apply]
    exact Subtype.ext he
  · rintro ⟨g, hg, rfl⟩
    let a : CarrierHull.carrierPSLGroup B hc l s z hz :=
      ⟨CarrierHull.pslHom B.surface l g, ⟨g, hg, rfl⟩⟩
    refine ⟨a, ?_⟩
    change (l.equivalence.symm ⟨(a : PSL2), _⟩ : SL(2, ℝ)) = (g : SL(2, ℝ))
    apply congrArg Subtype.val
    apply l.equivalence.injective
    rw [l.equivalence.apply_symm_apply]
    rfl

/-- The original project map is unchanged by every actual inherited matrix. -/
theorem source_project_inherited (a : (inheritedLift B hc l s z hz).group) (x : ℍ) :
    B.surface.project (a • x) = B.surface.project x :=
  CarrierMonodromy.source_project_smul B.surface hc l
    (Subgroup.inclusion (inheritedLift_group_le B hc l s z hz) a) x

theorem inheritedLift_discrete : DiscreteTopology (inheritedLift B hc l s z hz).group := by
  exact DiscreteTopology.of_subset (CoherentLift.source_lift_discrete B.surface l)
    (inheritedLift_group_le B hc l s z hz)

theorem inheritedLift_free : IsCancelSMul (inheritedLift B hc l s z hz).group ℍ := by
  let : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
  rw [isCancelSMul_iff_eq_one_of_smul_eq]
  intro a x ha
  apply (Subgroup.inclusion_injective (inheritedLift_group_le B hc l s z hz))
  exact IsCancelSMul.eq_one_of_smul (g := Subgroup.inclusion
    (inheritedLift_group_le B hc l s z hz) a) ha

end WP.V5.Stage1.CarrierNative
