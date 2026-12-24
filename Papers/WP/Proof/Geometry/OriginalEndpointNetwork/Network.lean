import Papers.WP.Proof.Geometry.OriginalEndpointNetwork.Comparison
import Papers.WP.Proof.Critical.ShortConfigurationDartCounts

noncomputable section
universe u v
namespace WP.V5.Stage1.ActualEndpoint
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry Set
open WP.Critical.ShortConfiguration
open scoped Classical BigOperators

/-- The old count-free segment specification is now actually PROVED on the
complete source geometry. It is an output, never an extra source premise. -/
theorem source_segment_geometry (B : BorderedGeometry.{u, v})
    (hc : B.surface.domain = univ) : SegmentClassics B :=
  ⟨actual_complete_endpoint_comparison B hc⟩

/-- The literal finite graph of the original physical tuple: actual trace
crossings and period subdivisions, with original curve labels and multiple
edges retained. No segment, count or graph-existence hypothesis is required. -/
def actualNetwork (B : BorderedGeometry.{u, v}) (hc : B.surface.domain = univ)
    {r : ℕ} (γ : Fin r → B.curves.Primitive) (hinj : Function.Injective γ)
    (hsimple : ∀ i, SimpleTrace B (γ i)) (L : ℝ) (hL : 0 < L)
    (hlength : ∀ i, B.curves.length (γ i) ≤ L) : EmbeddedNetwork.{u, 0} B.surface.Point :=
  tupleEmbeddedNetwork B (source_segment_geometry B hc) γ hinj hsimple L hL hlength

variable (B : BorderedGeometry.{u, v}) (hc : B.surface.domain = univ)
    {r : ℕ} (γ : Fin r → B.curves.Primitive) (hinj : Function.Injective γ)
    (hsimple : ∀ i, SimpleTrace B (γ i)) (L : ℝ) (hL : 0 < L)
    (hlength : ∀ i, B.curves.length (γ i) ≤ L)

/-- Exact original curve-union support, not a freely supplied graph carrier. -/
theorem actualNetwork_support :
    (actualNetwork B hc γ hinj hsimple L hL hlength).support = ⋃ i, B.curves.trace (γ i) :=
  tupleEmbeddedNetwork_support B (source_segment_geometry B hc) γ hinj hsimple L hL hlength

/-- Uniform original source vertex bound with its exact segmentScale. -/
theorem actualNetwork_vertices_bound :
    (actualNetwork B hc γ hinj hsimple L hL hlength).vertices.card ≤
      r*r*(Nat.floor (L/segmentScale L)+1)^2+r :=
  tupleEmbeddedNetwork_vertices_bound B (source_segment_geometry B hc) γ hinj hsimple L hL hlength

/-- Uniform original source edge bound, preserving loops and multiple edges. -/
theorem actualNetwork_edges_bound :
    Nat.card (actualNetwork B hc γ hinj hsimple L hL hlength).Edge ≤
      r*(r*r*(Nat.floor (L/segmentScale L)+1)^2+1) :=
  tupleEmbeddedNetwork_edges_bound B (source_segment_geometry B hc) γ hinj hsimple L hL hlength

/-- Every original physical curve period is counted exactly once. -/
theorem actualNetwork_total_length :
    (∑ e : (actualNetwork B hc γ hinj hsimple L hL hlength).Edge,
      ((actualNetwork B hc γ hinj hsimple L hL hlength).finish e -
        (actualNetwork B hc γ hinj hsimple L hL hlength).start e)) =
      ∑ i, B.curves.length (γ i) :=
  tupleEmbeddedNetwork_total_length B (source_segment_geometry B hc) γ hinj hsimple L hL hlength

/-- In particular its actual total physical edge length is at most rL. -/
theorem actualNetwork_total_length_le :
    (∑ e : (actualNetwork B hc γ hinj hsimple L hL hlength).Edge,
      ((actualNetwork B hc γ hinj hsimple L hL hlength).finish e -
        (actualNetwork B hc γ hinj hsimple L hL hlength).start e)) ≤ (r : ℝ)*L := by
  rw [actualNetwork_total_length]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlength i)

/-- For every rotation of THIS actual graph, its complete dart walks have
exactly twice the original total physical tuple length. This does not assert
that an arbitrary rotation is the actual surface regular neighborhood. -/
theorem actualNetwork_boundary_walk_length
    (R : NetworkRotation (actualNetwork B hc γ hinj hsimple L hL hlength)) :
    (∑ c, ∑ d ∈ R.cycleDarts (actualNetwork B hc γ hinj hsimple L hL hlength) c,
      ((actualNetwork B hc γ hinj hsimple L hL hlength).finish d.1 -
        (actualNetwork B hc γ hinj hsimple L hL hlength).start d.1)) =
      2*∑ i, B.curves.length (γ i) :=
  tupleEmbeddedNetwork_boundary_walk_length B (source_segment_geometry B hc)
    γ hinj hsimple L hL hlength R

/-- The source's 2rL dart-walk budget, without any segment or desired
perimeter estimate as an input. Actual neighborhood realization stays separate. -/
theorem actualNetwork_boundary_walk_length_le
    (R : NetworkRotation (actualNetwork B hc γ hinj hsimple L hL hlength)) :
    (∑ c, ∑ d ∈ R.cycleDarts (actualNetwork B hc γ hinj hsimple L hL hlength) c,
      ((actualNetwork B hc γ hinj hsimple L hL hlength).finish d.1 -
        (actualNetwork B hc γ hinj hsimple L hL hlength).start d.1)) ≤ 2*(r : ℝ)*L :=
  tupleEmbeddedNetwork_boundary_walk_length_le B (source_segment_geometry B hc)
    γ hinj hsimple L hL hlength R

/-- Uniform finite cycle count for every rotation of the same actual graph. -/
theorem actualNetwork_boundary_cycle_bound
    (R : NetworkRotation (actualNetwork B hc γ hinj hsimple L hL hlength)) :
    Nat.card (R.BoundaryCycle (actualNetwork B hc γ hinj hsimple L hL hlength)) ≤
      2*(r*(r*r*(Nat.floor (L/segmentScale L)+1)^2+1)) :=
  tupleEmbeddedNetwork_boundary_cycle_bound B (source_segment_geometry B hc)
    γ hinj hsimple L hL hlength R

end WP.V5.Stage1.ActualEndpoint
