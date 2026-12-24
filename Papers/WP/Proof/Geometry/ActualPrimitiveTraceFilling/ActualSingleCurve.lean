import Papers.WP.Proof.Geometry.ActualPrimitiveTraceFilling.FullFilling
import Papers.WP.Proof.Geometry.ActualPrimitiveNetwork.Support

/-! Concrete original SINGLE primitive, with its actual finite self-crossing
network and true OWN supporting core. No abstract supplied graph/trace/pi1
or filling property remains on this public producer. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.PrimitiveFilling
open Set WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.PrimitiveNetwork
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.Critical.ShortConfiguration

/-- Exact actual nonsimple primitive specialization: original class, entire
native interior trace, no physical slot, actual WHOLE trace-pi1 surjection
at every basepoint into its OWN support, and literal original FullFilling. -/
theorem actual_nonsimple_support_fullFilling (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (l : SL2Lift (sourceDeck B.surface))
    (γ : B.curves.Primitive) (hns : ¬SimpleTrace B γ) :
    ∃ β : (actualNonsimpleSupport B hc l γ hns).piece.model.curves.Primitive,
      (actualNonsimpleSupport B hc l γ hns).piece.primitiveProjection β=γ ∧
      (actualNonsimpleSupport B hc l γ hns).piece.model.curves.trace β ⊆
        intrinsicInterior (actualNonsimpleSupport B hc l γ hns).piece.model ∧
      (∀ j : Fin (actualNonsimpleSupport B hc l γ hns).piece.model.boundaries,
        β ≠ (actualNonsimpleSupport B hc l γ hns).piece.boundary.curve j) ∧
      (∀ p : (actualNonsimpleSupport B hc l γ hns).piece.model.curves.trace β,
        Function.Surjective (FundamentalGroup.map
          (⟨Subtype.val,continuous_subtype_val⟩ : C((actualNonsimpleSupport B hc l γ hns).piece.model.curves.trace β,
            (actualNonsimpleSupport B hc l γ hns).piece.model.surface.Point)) p)) ∧
      FullFilling (actualNonsimpleSupport B hc l γ hns).piece.model
        (actualNonsimpleSupport B hc l γ hns).piece.boundary β := by
  let N := actualPrimitiveNetwork B hc l γ
  let : PreconnectedSpace N.support := actualPrimitiveNetwork_preconnected B hc l γ
  exact exists_native_nonsimple_full_filling B hc l {γ}
    ((B.curves.representative γ).axis 0) (singleton_axis_point B γ) N
    (actualPrimitiveNetwork_support_carrier B hc l γ)
    (Or.inr ⟨γ,Finset.mem_singleton_self γ,hns⟩) γ hns
    (actualPrimitiveNetwork_support B hc l γ) (actualPrimitiveNetwork_axis B hc l γ)

/-- The EXACT three mathematical clauses needed by the existing original
FullSingleCurveFillingClassics.fills head, on the SAME actual support. -/
theorem actual_nonsimple_support_fills_clause (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (l : SL2Lift (sourceDeck B.surface))
    (γ : B.curves.Primitive) (hns : ¬SimpleTrace B γ) :
    ∃ β : (actualNonsimpleSupport B hc l γ hns).piece.model.curves.Primitive,
      (actualNonsimpleSupport B hc l γ hns).piece.primitiveProjection β=γ ∧
      (actualNonsimpleSupport B hc l γ hns).piece.model.curves.trace β ⊆
        intrinsicInterior (actualNonsimpleSupport B hc l γ hns).piece.model ∧
      FullFilling (actualNonsimpleSupport B hc l γ hns).piece.model
        (actualNonsimpleSupport B hc l γ hns).piece.boundary β := by
  obtain ⟨β,hβ,hi,_hne,_hpi,hff⟩ := actual_nonsimple_support_fullFilling B hc l γ hns
  exact ⟨β,hβ,hi,hff⟩

end WP.V5.Stage1.PrimitiveFilling
