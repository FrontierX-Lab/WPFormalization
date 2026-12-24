import Papers.WP.Proof.Geometry.ActualRegularNeighborhoodTransport.Network

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v w
open Set
open scoped Classical
namespace WP.V5.Stage1.NeighborhoodTransport
open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry

variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
  (e : X ≃ᵢ Y) (N : EmbeddedNetwork.{u,w} X)

def imageHomeomorph (S : Set X) : S ≃ₜ e '' S := e.toHomeomorph.image S

theorem isometry_image_interior (S : Set X) : e '' interior S = interior (e '' S) :=
  e.toHomeomorph.image_interior S

theorem isometry_image_closure (S : Set X) : e '' closure S = closure (e '' S) :=
  e.toHomeomorph.image_closure S

theorem isometry_image_frontier (S : Set X) : e '' frontier S = frontier (e '' S) :=
  e.toHomeomorph.image_frontier S

def supportHomeomorph : N.support ≃ₜ (mapNetwork e N).support :=
  (imageHomeomorph e N.support).trans (Homeomorph.setCongr (mapNetwork_support e N).symm)

def frontierHomeomorph (S : Set X) :
    {p : S // p.val ∈ frontier S} ≃ₜ {p : e '' S // p.val ∈ frontier (e '' S)} :=
  (imageHomeomorph e S).subtype fun p => by
    change p.val ∈ frontier S ↔ e p.val ∈ frontier (e '' S)
    rw [← isometry_image_frontier]
    exact e.injective.mem_set_image.symm

/-- A genuine isometry transports the COMPLETE regular-neighborhood data,
including the exact boundary-to-dart-walk retraction. This constructs no
neighborhood from a bare graph and introduces no classical input. -/
def mapNeighborhood (D : NeighborhoodData N) : NeighborhoodData (mapNetwork e N) where
  rotation := mapRotation e N D.rotation
  region := e '' D.region
  compact := D.compact.image e.continuous
  regular_closed := by
    rw [← isometry_image_interior, ← isometry_image_closure, D.regular_closed]
  support_interior := by
    rw [mapNetwork_support, ← isometry_image_interior]
    exact image_mono D.support_interior
  boundaryHomeo := (walkHomeomorph e N D.rotation).symm.trans
    (D.boundaryHomeo.trans (frontierHomeomorph e D.region))
  retract := {
    toFun p := supportHomeomorph e N (D.retract ((imageHomeomorph e D.region).symm p))
    continuous_toFun := (supportHomeomorph e N).continuous.comp
      (D.retract.continuous.comp (imageHomeomorph e D.region).symm.continuous) }
  deformation := by
    obtain ⟨H⟩ := D.deformation
    refine ⟨{
      toFun p := (imageHomeomorph e D.region)
        (H (p.1, (imageHomeomorph e D.region).symm p.2))
      continuous_toFun := (imageHomeomorph e D.region).continuous.comp
        (H.continuous.comp (continuous_fst.prodMk
          ((imageHomeomorph e D.region).symm.continuous.comp continuous_snd)))
      map_zero_left p := by
        change (imageHomeomorph e D.region) (H (0, (imageHomeomorph e D.region).symm p)) = p
        rw [ContinuousMap.HomotopyWith.apply_zero]
        exact (imageHomeomorph e D.region).apply_symm_apply p
      map_one_left p := by
        apply Subtype.ext
        simp only [ContinuousMap.HomotopyWith.apply_one]
        rfl
      prop' t p hp := ?_ }⟩
    change (imageHomeomorph e D.region) (H (t, (imageHomeomorph e D.region).symm p)) = p
    have hp' : ((imageHomeomorph e D.region).symm p).val ∈ N.support := by
      apply (mapNetwork_mem_support e N _).mp
      change e (e.symm p.val) ∈ (mapNetwork e N).support
      rw [e.apply_symm_apply]
      exact hp
    rw [H.eq_fst t hp']
    exact (imageHomeomorph e D.region).apply_symm_apply p
  boundary_retract p := by
    apply Subtype.ext
    change e (D.retract ((imageHomeomorph e D.region).symm
      ((imageHomeomorph e D.region)
        (D.boundaryHomeo ((walkHomeomorph e N D.rotation).symm p)).val))).val =
          boundaryWalk (mapNetwork e N) (mapRotation e N D.rotation) p
    rw [Homeomorph.symm_apply_apply]
    have h := D.boundary_retract ((walkHomeomorph e N D.rotation).symm p)
    have hval := congrArg (fun q : N.support => e q.val) h
    simpa only [Homeomorph.apply_symm_apply] using
      hval.trans (mapped_boundaryWalk e N D.rotation
        ((walkHomeomorph e N D.rotation).symm p)).symm

end WP.V5.Stage1.NeighborhoodTransport
