import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.OriginalAxesHull
import Papers.WP.Proof.Local.FullWordCut.AxisSets
import Papers.WP.Proof.Local.CuspLabels.Axial
import Papers.WP.Proof.Local.ClusterHulls.HullTransport

/-! The projected original core is independent of the representative chosen
in a connected open domain. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace WP.V5.Spectral.Classical

open WP.Geometry.HyperbolicModel WP.V5.Local WP.V5.Local.BasedCarrier
open WP.V5.Local.Joint WP.V5.Stage1 WP.V5.Stage1.CyclicMetric
open WP.V5.Local.ConformalWitness.AnchoredHull

/-- Conjugating the monodromy group of any actual hull transports its axial
union by the same isometry. -/
theorem actual_axialUnion_map_conj (G : Subgroup PSL2) (S : PSL2) :
    CoreCover.axialUnion (G.map (MulAut.conj S).toMonoidHom) =
      (fun z : ℍ => S • z) '' CoreCover.axialUnion G := by
  ext z
  constructor
  · intro hz
    obtain ⟨b, hb⟩ := mem_iUnion.mp hz
    obtain ⟨hAx, hz⟩ := mem_iUnion.mp hb
    obtain ⟨a, ha, he⟩ := Subgroup.mem_map.mp b.property
    change S * a * S⁻¹ = b.val at he
    have hA : IsAxial a := by
      have hp := CuspLabels.isAxial_conjugate hAx S⁻¹
      rw [← he] at hp
      convert hp using 1
      group
    rw [← he, FullWordCut.axisSet_conjugate] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact ⟨w, mem_iUnion.mpr ⟨⟨a, ha⟩, mem_iUnion.mpr ⟨hA, hw⟩⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨a, ha⟩ := mem_iUnion.mp hw
    obtain ⟨hAx, hw⟩ := mem_iUnion.mp ha
    refine mem_iUnion.mpr ⟨⟨S * a.val * S⁻¹, Subgroup.mem_map.mpr ⟨a.val, a.property, rfl⟩⟩,
      mem_iUnion.mpr ⟨CuspLabels.isAxial_conjugate hAx S, ?_⟩⟩
    rw [FullWordCut.axisSet_conjugate]
    exact ⟨w, hw, rfl⟩

/-- The conjugated core is the same geometric hull moved by the conjugator. -/
theorem actual_coreDomain_map_conj (G : Subgroup PSL2) (S : PSL2) :
    CoreCover.coreDomain (G.map (MulAut.conj S).toMonoidHom) =
      (fun z : ℍ => S • z) '' CoreCover.coreDomain G := by
  unfold CoreCover.coreDomain
  rw [actual_axialUnion_map_conj]
  exact ClusterHulls.hull_image (IsometryEquiv.constSMul S) _

variable (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (l : SL2Lift Γ)
local instance : DiscreteTopology l.group := CoherentLift.lift_discrete Γ l
local instance : IsCancelSMul l.group ℍ := CoherentLift.lift_free Γ l

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem originalDomain_group_eq_stabilizer_image (D : Set (OrbitSurface l.group)) (x : ℍ) :
    originalDomainPSLGroup Γ l D x =
      (MulAction.stabilizer l.group (connectedComponentIn (OrbitSurface.projection l.group ⁻¹' D) x)).map
        (Γ.subtype.comp l.equivalence.toMonoidHom) := by
  ext g
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨b, hb, he⟩ := Subgroup.mem_map.mp a.property
    refine Subgroup.mem_map.mpr ⟨b, hb, ?_⟩
    change (l.equivalence b : PSL2) =
      (l.equivalence (Subgroup.inclusion (componentGroup_le l.group D x) a) : PSL2)
    exact congrArg (fun d : l.group => (l.equivalence d : PSL2)) (Subtype.ext he)
  · rintro ⟨b, hb, rfl⟩
    exact ⟨⟨b, Subgroup.mem_map.mpr ⟨b, hb, rfl⟩⟩, rfl⟩

/-- Changing the lift by an original deck element conjugates the actual
component subgroup and transports the entire upstairs geometric core. -/
theorem actual_original_core_change_lift (D : Set (OrbitSurface l.group)) (x : ℍ)
    (hx : OrbitSurface.projection l.group x ∈ D) (a : l.group) :
    CoreCover.coreDomain (originalDomainPSLGroup Γ l D (a • x)) =
      (fun z : ℍ => a • z) '' CoreCover.coreDomain (originalDomainPSLGroup Γ l D x) := by
  let C := connectedComponentIn (OrbitSurface.projection l.group ⁻¹' D) x
  let f := Γ.subtype.comp l.equivalence.toMonoidHom
  have hSet : connectedComponentIn (OrbitSurface.projection l.group ⁻¹' D) (a • x) = a • C :=
    (deck_image_component l.group D x hx a).symm
  have hMaps : ((MulAction.stabilizer l.group C).map (MulAut.conj a).toMonoidHom).map f =
      ((MulAction.stabilizer l.group C).map f).map (MulAut.conj (f a)).toMonoidHom := by
    rw [Subgroup.map_map, Subgroup.map_map]
    congr 1
    ext b
    change f (a * b * a⁻¹) = f a * f b * (f a)⁻¹
    simp only [map_mul, map_inv]
  rw [originalDomain_group_eq_stabilizer_image, originalDomain_group_eq_stabilizer_image, hSet,
    MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  change CoreCover.coreDomain (((MulAction.stabilizer l.group C).map (MulAut.conj a).toMonoidHom).map f) = _
  rw [hMaps, actual_coreDomain_map_conj]
  congr 1
  funext z
  change (l.equivalence a : PSL2) • z = (a : SL(2, ℝ)) • z
  rw [← l.projects a]
  rfl

/-- The actual projected core is independent of the point and lift used in
a connected open sign domain. -/
theorem actual_projected_original_hull_eq_of_basepoint
    (D : Set (OrbitSurface l.group)) (hD : IsOpen D) (hConn : IsConnected D)
    (x y : ℍ) (hx : OrbitSurface.projection l.group x ∈ D)
    (hy : OrbitSurface.projection l.group y ∈ D) :
    OrbitSurface.projection l.group '' CoreCover.coreDomain (originalDomainPSLGroup Γ l D x) =
      OrbitSurface.projection l.group '' CoreCover.coreDomain (originalDomainPSLGroup Γ l D y) := by
  let : LocallyPathConnectedSpace (OrbitSurface l.group) :=
    (OrbitSurface.isOpenQuotientMap_projection l.group).isQuotientMap.locallyPathConnectedSpace
  have : PathConnectedSpace D := isPathConnected_iff_pathConnectedSpace.mp
    (hD.isConnected_iff_isPathConnected.mp hConn)
  have hImage := component_image_eq_region l.group D x hx
  have hyImage : OrbitSurface.projection l.group y ∈ OrbitSurface.projection l.group ''
      connectedComponentIn (OrbitSurface.projection l.group ⁻¹' D) x := by rw [hImage]; exact hy
  obtain ⟨z, hz, he⟩ := hyImage
  obtain ⟨a, ha⟩ := (OrbitSurface.projection_eq_iff l.group _ _).mp he
  have hzD : OrbitSurface.projection l.group z ∈ D := connectedComponentIn_subset (OrbitSurface.projection l.group ⁻¹' D) x hz
  have hGroup : originalDomainPSLGroup Γ l D z = originalDomainPSLGroup Γ l D x := by
    rw [originalDomain_group_eq_stabilizer_image, originalDomain_group_eq_stabilizer_image,
      connectedComponentIn_eq hz]
  rw [← ha, actual_original_core_change_lift Γ l D z hzD a, hGroup, image_image]
  congr 1
  ext p
  exact (OrbitSurface.projection_smul l.group a p).symm

end WP.V5.Spectral.Classical
