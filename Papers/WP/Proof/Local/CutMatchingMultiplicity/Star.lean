import Papers.WP.Proof.Local.CutMatchingMultiplicity.Torsor
import Papers.WP.Proof.Local.CarrierRootAutomorphisms.Flips

/-! Complete cut matchings, rather than only their edge-flip shadows.
The required root rigidity is supplied by the true star and 2*h+k<g. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Set
open scoped Classical BigOperators
namespace WP.V5.CutMatching
open WP.External WP.V5.Local.CutSlot WP.V5.CarrierRootAut
variable {n r k:ℕ}(D:MulticurveCutData n r)(c:Fin D.components)
  (lab:Fin k≃CarrierSide D c)
  (hStar:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c)
  (hConnected:D.ConnectedWithin Finset.univ)(g:ℕ)
  (hEuler:(∑v:Fin D.components,D.genus v)+r+1=g+D.components)
  (hLarge:2*D.genus c+k<g)

/-- Every permitted full side vector has a genuine whole-descriptor map. -/
def isomorphismOfFlip (b:{b:Fin r→Bool //D.FlipPreserves b}) : D.Isomorphism D where
  vertexEquiv:=b.property.choose
  flip:=b.val
  genus_eq:=b.property.choose_spec.1
  cusp_eq:=b.property.choose_spec.2.1
  edge_eq:=b.property.choose_spec.2.2

include lab hStar hConnected g hEuler hLarge in
/-- Vertex rigidity proves that no additional hidden matching multiplicity
survives the allowed loop-side vectors. Neither orientation is discarded. -/
def starAutFlipEquiv : (D.Isomorphism D)≃{b:Fin r→Bool //D.FlipPreserves b} where
  toFun a:=⟨a.flip,⟨a.vertexEquiv,a.genus_eq,a.cusp_eq,a.edge_eq⟩⟩
  invFun:=isomorphismOfFlip D
  left_inv a:=by
    apply isomorphism_ext
    · apply Equiv.ext
      intro v
      exact (automorphism_vertices_fixed D c lab hStar hConnected g hEuler hLarge _ v).trans
        (automorphism_vertices_fixed D c lab hStar hConnected g hEuler hLarge a v).symm
    · rfl
  right_inv b:=Subtype.ext rfl

include lab hStar hConnected g hEuler hLarge in
theorem actual_matching_card (E:MulticurveCutData n r)(I:E.Isomorphism D) :
    Nat.card (E.Isomorphism D)=D.orientationStabilizerIndex := by
  change Nat.card (E.Isomorphism D)=Nat.card {b:Fin r→Bool //D.FlipPreserves b}
  exact Nat.card_congr ((matchingAutEquiv I).trans
    (starAutFlipEquiv D c lab hStar hConnected g hEuler hLarge))

include lab hStar hConnected g hEuler hLarge in
theorem actual_matching_card_loop_power (E:MulticurveCutData n r)(I:E.Isomorphism D) :
    Nat.card (E.Isomorphism D)=2^(selfEdges D c).card := by
  rw [actual_matching_card D c lab hStar hConnected g hEuler hLarge E I]
  exact orientationIndex_eq_self_power D c lab hStar hConnected g hEuler hLarge

include lab hStar hConnected g hEuler hLarge in
theorem finite_actual_matchings (E:MulticurveCutData n r)(I:E.Isomorphism D) :
    Finite (E.Isomorphism D) :=
  Finite.of_equiv {b:Fin r→Bool //D.FlipPreserves b}
    (((matchingAutEquiv I).trans (starAutFlipEquiv D c lab hStar hConnected g hEuler hLarge)).symm)

end WP.V5.CutMatching
