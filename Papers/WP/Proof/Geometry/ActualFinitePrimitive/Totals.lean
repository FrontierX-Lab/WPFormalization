import Papers.WP.Proof.Geometry.ActualFinitePrimitive.Catalogue

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical BigOperators
namespace WP.V5.Stage1.FinitePrimitive
open Set Finset WP.V5.Local WP.V5.Local.Joint WP.Critical.ShortConfiguration
open WP.External.HyperbolicPacking
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
    (l : SL2Lift (sourceDeck B.surface))

/-- The genuine catalogue bijection counts every original set element once. -/
theorem catalogue_length_sum (s : Finset B.curves.Primitive) :
    (∑ i : Fin s.card, B.curves.length (catalogueTuple B s i)) = ∑ δ ∈ s, B.curves.length δ := by
  calc
    _ = ∑ δ : s, B.curves.length δ.val :=
      (s.equivFin.symm).sum_comp (fun δ : s => B.curves.length δ.val)
    _ = _ := Finset.sum_coe_sort (s := s) (f := fun δ => B.curves.length δ)

/-- Exact physical length, independently of the enumeration choice. -/
theorem catalogueNetwork_total_length (s : Finset B.curves.Primitive) :
    (∑ e : (catalogueNetwork B hc l s).Edge,
      ((catalogueNetwork B hc l s).finish e - (catalogueNetwork B hc l s).start e)) =
      ∑ δ ∈ s, B.curves.length δ :=
  (actualFamilyNetwork_total_length B hc l (catalogueTuple B s) (catalogueTuple_injective B s)).trans
    (catalogue_length_sum B s)

end WP.V5.Stage1.FinitePrimitive
