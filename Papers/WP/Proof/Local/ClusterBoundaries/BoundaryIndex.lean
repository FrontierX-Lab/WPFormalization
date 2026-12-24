import Papers.WP.Proof.Local.ClusterBoundaries.WordAvoidance

/-! Formal boundary slots remain distinct. Only their actual ambient
primitive geodesic images are deduplicated for the geometric cutting set. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.ClusterBoundaries
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WordClusters WP.V5.Local.SupportCut WP.V5.Local.CutTree
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (h : DeckRegularity B.surface) (W : Finset PSL2)
  (D : WordRootFamily (sourceGroup B.surface h) W) (P : SupportingPieceClassics B hc)

abbrev SupportCluster := {c : Cluster B hc h W D // Nonannular B hc h W D c}
abbrev SupportSlot := Σ c : SupportCluster B hc h W D,
  Fin (clusterSupport B hc h W D P c.val c.property).piece.model.boundaries

def supportSlotCurve (t : SupportSlot B hc h W D P) : B.curves.Primitive :=
  (clusterSupport B hc h W D P t.1.val t.1.property).piece.primitiveProjection
    ((clusterSupport B hc h W D P t.1.val t.1.property).piece.boundary.curve t.2)

def allBoundaryClasses : Finset B.curves.Primitive :=
  Finset.univ.image (supportSlotCurve B hc h W D P)

def allBoundaryClass (i : Fin (allBoundaryClasses B hc h W D P).card) : B.curves.Primitive :=
  ((allBoundaryClasses B hc h W D P).equivFin.symm i).val

theorem allBoundaryClass_injective : Function.Injective (allBoundaryClass B hc h W D P) := by
  intro i j he
  apply (allBoundaryClasses B hc h W D P).equivFin.symm.injective
  exact Subtype.ext he

theorem allBoundaryClass_exists_slot (i : Fin (allBoundaryClasses B hc h W D P).card) :
    ∃ t : SupportSlot B hc h W D P, supportSlotCurve B hc h W D P t = allBoundaryClass B hc h W D P i := by
  have hm := ((allBoundaryClasses B hc h W D P).equivFin.symm i).property
  exact (Finset.mem_image.mp hm).imp (fun _ ht => ht.2)

def supportSlotToCut (t : SupportSlot B hc h W D P) : Fin (allBoundaryClasses B hc h W D P).card :=
  (allBoundaryClasses B hc h W D P).equivFin
    ⟨supportSlotCurve B hc h W D P t, Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩⟩

@[simp] theorem allBoundaryClass_slotToCut (t : SupportSlot B hc h W D P) :
    allBoundaryClass B hc h W D P (supportSlotToCut B hc h W D P t) = supportSlotCurve B hc h W D P t := by
  unfold allBoundaryClass supportSlotToCut
  rw [Equiv.symm_apply_apply]

theorem supportSlotToCut_surjective : Function.Surjective (supportSlotToCut B hc h W D P) := by
  intro i
  obtain ⟨t, ht⟩ := allBoundaryClass_exists_slot B hc h W D P i
  refine ⟨t, allBoundaryClass_injective B hc h W D P ?_⟩
  rw [allBoundaryClass_slotToCut, ht]

def allBoundaryAxes : Fin (allBoundaryClasses B hc h W D P).card → PSLAxis (sourceGroup B.surface h) :=
  fun i => sourceCurveAxis B.surface B.curves h (allBoundaryClass B hc h W D P i)

/-- Each geometric cut curve is simple. Pairwise disjointness across distinct
supports is a separate geometric obligation, not assumed or claimed here. -/
theorem allBoundaryClass_simple (i : Fin (allBoundaryClasses B hc h W D P).card) :
    SimpleTrace B (allBoundaryClass B hc h W D P i) := by
  obtain ⟨⟨c, j⟩, ht⟩ := allBoundaryClass_exists_slot B hc h W D P i
  exact ht ▸ (clusterSupport B hc h W D P c.val c.property).piece.boundary_simple j

end WP.V5.Local.ClusterBoundaries
