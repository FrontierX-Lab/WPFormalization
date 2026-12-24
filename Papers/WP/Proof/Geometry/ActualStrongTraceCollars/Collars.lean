import Papers.WP.Proof.Geometry.ActualRegularNeighborhoodTransport.Inverse
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.SpineCollars

/-! OWN collar transport. The predicate is the exact old collar statement,
now expressed for the SAME graph in an arbitrary source universe. It is
not an additional source field or an assumed filling conclusion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v w
open scoped Classical
namespace WP.V5.Stage1.StrongTrace
open Set WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry
open WP.External.ShortLoopStraighteningGeometry NeighborhoodTransport

/-- Literal collars of the produced neighborhood minus its SAME graph. -/
def SpineCollars {X : Type u} [MetricSpace X]
    {N : EmbeddedNetwork.{u,w} X} (D : NeighborhoodData N) : Prop :=
  ∃ E : (BoundaryWalkSpace N D.rotation × Ici (0 : ℝ)) ≃ₜ
      {p : D.region | p.val ∉ N.support},
    ∀ q, (E (q, ⟨0, by simp⟩)).val = (D.boundaryHomeo q).val

/-- Genuine isometry transport of the full SAME-D spine collar, with the
original dart walk and exact zero-circle maps preserved. -/
theorem map_spineCollars {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (e : X ≃ᵢ Y) (N : EmbeddedNetwork.{u,w} X) (D : NeighborhoodData N)
    (hD : SpineCollars D) : SpineCollars (mapNeighborhood e N D) := by
  obtain ⟨E, hE⟩ := hD
  let R := imageHomeomorph e D.region
  let S : {p : D.region | p.val ∉ N.support} ≃ₜ
      {p : e '' D.region | p.val ∉ (mapNetwork e N).support} := R.subtype (fun p => by
    change p.val ∉ N.support ↔ e p.val ∉ (mapNetwork e N).support
    exact not_congr (mapNetwork_mem_support e N p.val).symm)
  refine ⟨(((walkHomeomorph e N D.rotation).symm).prodCongr
    (Homeomorph.refl (Ici (0 : ℝ)))).trans (E.trans S), ?_⟩
  intro q
  change R (E ((walkHomeomorph e N D.rotation).symm q, ⟨0, by simp⟩)).val =
    R (D.boundaryHomeo ((walkHomeomorph e N D.rotation).symm q)).val
  exact congrArg R (hE _)

end WP.V5.Stage1.StrongTrace
