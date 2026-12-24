import Papers.WP.Proof.Topology.RationalFiniteNativeGraphHomology
import Papers.WP.Proof.Topology.RationalDiskBoundaryHomology

set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric _root_.Topology

namespace WP.Topology.RationalSingleDisk

abbrev Plane := Fin 2 → ℝ
abbrev Disk := RationalHomology.unitDisk 2
abbrev Sphere := sphere (0 : Plane) 1

def innerRadius : ℝ := 1 / 3
def outerRadius : ℝ := 2 / 3

lemma radii : 0 < innerRadius ∧ innerRadius < outerRadius ∧ outerRadius < 1 := by
  norm_num [innerRadius, outerRadius]

/-- Exactly the already constructed characteristic-map conditions,
with no desired comparison data. -/
structure Attachment (X : Type) [TopologicalSpace X] (B : Set X) where
  characteristic : Plane → X
  continuous : ContinuousOn characteristic (closedBall 0 1)
  interior_bijective : BijOn characteristic (ball 0 1) Bᶜ
  boundary_maps : MapsTo characteristic (sphere 0 1) B
  covers : characteristic '' closedBall 0 1 = univ

variable {X : Type} [TopologicalSpace X] {B : Set X} (c : Attachment X B)

def quotientMap (x : Disk) : X := c.characteristic x.val

lemma quotientMap_continuous : Continuous (quotientMap c) :=
  continuousOn_iff_continuous_domRestrict.mp c.continuous

lemma quotientMap_surjective : Function.Surjective (quotientMap c) := by
  intro y
  obtain ⟨x, hx, he⟩ := c.covers ▸ mem_univ y
  exact ⟨⟨x, hx⟩, he⟩

lemma disk_norm_le (x : Disk) : ‖x.val‖ ≤ 1 := mem_closedBall_zero_iff.mp x.property

/-- The preimage statement is on the closed disk, not on an arbitrary extension to the plane. -/
lemma quotient_mem_boundary (x : Disk) : quotientMap c x ∈ B ↔ ‖x.val‖ = 1 := by
  constructor
  · intro hx
    have hn := disk_norm_le x
    by_contra he
    have ht : x.val ∈ ball (0 : Plane) 1 := mem_ball_zero_iff.mpr (lt_of_le_of_ne hn he)
    exact c.interior_bijective.mapsTo ht hx
  · intro hx
    exact c.boundary_maps (mem_sphere_zero_iff_norm.mpr hx)

lemma characteristic_sphere_image : c.characteristic '' sphere (0 : Plane) 1 = B := by
  apply subset_antisymm c.boundary_maps.image_subset
  intro y hy
  obtain ⟨x, rfl⟩ := quotientMap_surjective c y
  exact ⟨x.val, mem_sphere_zero_iff_norm.mpr ((quotient_mem_boundary c x).mp hy), rfl⟩

lemma interior_fiber {x y : Disk} (hx : ‖x.val‖ < 1)
    (he : quotientMap c x = quotientMap c y) : x = y := by
  have hy : ‖y.val‖ < 1 := by
    have hn : ‖y.val‖ ≠ 1 := by
      intro hy
      have hb : quotientMap c x ∈ B := he.symm ▸ (quotient_mem_boundary c y).mpr hy
      exact (ne_of_lt hx) ((quotient_mem_boundary c x).mp hb)
    exact lt_of_le_of_ne (disk_norm_le y) hn
  exact Subtype.ext (c.interior_bijective.injOn (mem_ball_zero_iff.mpr hx)
    (mem_ball_zero_iff.mpr hy) he)

lemma quotient_fiber {x y : Disk} (he : quotientMap c x = quotientMap c y) :
    x = y ∨ ‖x.val‖ = 1 ∧ ‖y.val‖ = 1 := by
  by_cases hx : ‖x.val‖ < 1
  · exact Or.inl (interior_fiber c hx he)
  · have hx' : ‖x.val‖ = 1 := le_antisymm (disk_norm_le x) (le_of_not_gt hx)
    exact Or.inr ⟨hx', (quotient_mem_boundary c y).mp
      (he ▸ (quotient_mem_boundary c x).mpr hx')⟩

def innerImage : Set X := c.characteristic '' closedBall 0 innerRadius
def neighborhood : Set X := (innerImage c)ᶜ
def openCell : Set X := c.characteristic '' ball 0 outerRadius

lemma quotient_mem_innerImage (x : Disk) :
    quotientMap c x ∈ innerImage c ↔ ‖x.val‖ ≤ innerRadius := by
  constructor
  · rintro ⟨y, hy, he⟩
    have hy' := mem_closedBall_zero_iff.mp hy
    let z : Disk := ⟨y, mem_closedBall_zero_iff.mpr (hy'.trans ((radii.2.1.trans radii.2.2).le))⟩
    have hz : z = x := interior_fiber c (hy'.trans_lt (radii.2.1.trans radii.2.2)) he
    exact hz ▸ hy'
  · intro hx
    exact ⟨x.val, mem_closedBall_zero_iff.mpr hx, rfl⟩

lemma quotient_mem_neighborhood (x : Disk) :
    quotientMap c x ∈ neighborhood c ↔ innerRadius < ‖x.val‖ := by
  change ¬quotientMap c x ∈ innerImage c ↔ _
  rw [quotient_mem_innerImage, not_le]

lemma quotient_mem_openCell (x : Disk) :
    quotientMap c x ∈ openCell c ↔ ‖x.val‖ < outerRadius := by
  constructor
  · rintro ⟨y, hy, he⟩
    have hy' := mem_ball_zero_iff.mp hy
    let z : Disk := ⟨y, mem_closedBall_zero_iff.mpr (hy'.trans radii.2.2).le⟩
    have hz : z = x := interior_fiber c (hy'.trans radii.2.2) he
    exact hz ▸ hy'
  · intro hx
    exact ⟨x.val, mem_ball_zero_iff.mpr hx, rfl⟩

lemma boundary_subset_neighborhood : B ⊆ neighborhood c := by
  intro y hy
  obtain ⟨x, rfl⟩ := quotientMap_surjective c y
  rw [quotient_mem_neighborhood, (quotient_mem_boundary c x).mp hy]
  exact radii.2.1.trans radii.2.2

variable [T2Space X]

lemma quotientMap_proper : IsProperMap (quotientMap c) :=
  (quotientMap_continuous c).isProperMap

lemma quotientMap_quotient : IsQuotientMap (quotientMap c) :=
  (quotientMap_proper c).isClosedMap.isQuotientMap (quotientMap_continuous c)
    (quotientMap_surjective c)

lemma neighborhood_open : IsOpen (neighborhood c) := by
  have hc : IsCompact (innerImage c) :=
    (isCompact_closedBall (0 : Plane) innerRadius).image_of_continuousOn
    (c.continuous.mono (closedBall_subset_closedBall (radii.2.1.trans radii.2.2).le))
  exact hc.isClosed.isOpen_compl

lemma openCell_open : IsOpen (openCell c) := by
  apply (quotientMap_quotient c).isOpen_preimage.mp
  have he : quotientMap c ⁻¹' openCell c = {x : Disk | ‖x.val‖ < outerRadius} := by
    ext x
    exact quotient_mem_openCell c x
  rw [he]
  exact isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const

lemma cover (x : X) : x ∈ interior (neighborhood c) ∨ x ∈ interior (openCell c) := by
  rw [(neighborhood_open c).interior_eq, (openCell_open c).interior_eq]
  obtain ⟨p, rfl⟩ := quotientMap_surjective c x
  by_cases hp : innerRadius < ‖p.val‖
  · exact Or.inl ((quotient_mem_neighborhood c p).mpr hp)
  · exact Or.inr ((quotient_mem_openCell c p).mpr ((le_of_not_gt hp).trans_lt radii.2.1))

end WP.Topology.RationalSingleDisk
