import Papers.WP.Proof.Geometry.ActualRegularNeighborhoodTransport.Neighborhood

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v w
open Set
open scoped Classical
namespace WP.V5.Stage1.NeighborhoodTransport
open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry

variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
  (e : X ≃ᵢ Y) (N : EmbeddedNetwork.{u,w} X)

/-- The FULL original network record, including every parameter value,
is recovered; this is not just a support-set equality. -/
theorem mapNetwork_inverse : mapNetwork e.symm (mapNetwork e N) = N := by
  cases N
  simp only [mapNetwork, Finset.image_image]
  congr 1
  · simp only [Function.comp_def, e.symm_apply_apply, Finset.image_id']
  · funext a t
    exact e.symm_apply_apply _

/-- Transport an actual mapped neighborhood BACK to the full original
network, preserving the exact existing NeighborhoodData type. -/
def pullNeighborhood (D : NeighborhoodData (mapNetwork e N)) : NeighborhoodData N :=
  (mapNetwork_inverse e N) ▸ mapNeighborhood e.symm (mapNetwork e N) D

end WP.V5.Stage1.NeighborhoodTransport
