import Papers.WP.Proof.Local.TwoRootCatalogue.Roots
import Papers.WP.Proof.Local.TwoRootContraction.Exterior

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.FullJointMatching
open WP.External WP.V5.CutMatching WP.V5.Stage1.TwoRootContraction
variable {n r:ℕ}(D E:MulticurveCutData n r)

/-- In ANY connected complete cut, the physical edge flip vector determines
the whole vertex map. The one-vertex/no-edge case is included separately;
a two-vertex exchange has a nontrivial flip and is not silently discarded. -/
theorem connected_flip_determines_vertex (hc:D.ConnectedWithin Finset.univ)
    (I J:D.Isomorphism E)(hf:I.flip=J.flip):I.vertexEquiv=J.vertexEquiv := by
  apply Equiv.ext
  intro v
  by_cases h:∀w:Fin D.components,w=v
  · obtain ⟨w,hw⟩:=I.vertexEquiv.surjective (J.vertexEquiv v)
    rw [h w] at hw
    exact hw
  · obtain ⟨w,hw⟩:=not_forall.mp h
    obtain ⟨q,hq,_⟩:=connected_subset_outgoing_side D hc {v} ⟨v,by simp⟩ w (by simpa using hw)
    have hqi:D.edgeVertex q=v:=by simpa only [Finset.mem_singleton] using hq
    have hI:=I.edge_eq q.1 q.2
    have hJ:=J.edge_eq q.1 q.2
    rw [hf] at hI
    simpa only [hqi] using hI.trans hJ.symm

/-- Complete fixed-edge automorphisms biject with ALL allowed flip vectors,
for connected cuts with ANY number of vertices. Both roots will be pooled
before using this result, so no root-preservation claim is imposed. -/
def connectedAutFlipEquiv (hc:D.ConnectedWithin Finset.univ):
    (D.Isomorphism D)≃{b:Fin r→Bool//D.FlipPreserves b} where
  toFun I:=⟨I.flip,⟨I.vertexEquiv,I.genus_eq,I.cusp_eq,I.edge_eq⟩⟩
  invFun b:=⟨b.property.choose,b.val,b.property.choose_spec.1,
    b.property.choose_spec.2.1,b.property.choose_spec.2.2⟩
  left_inv I:=by
    apply isomorphism_ext
    · exact connected_flip_determines_vertex D D hc _ I rfl
    · rfl
  right_inv b:=Subtype.ext rfl

end WP.V5.Stage1.FullJointMatching
