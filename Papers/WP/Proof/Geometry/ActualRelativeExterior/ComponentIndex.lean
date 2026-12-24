import Papers.WP.Proof.Geometry.ActualRelativeExterior.Circles

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.RelativeIncidence
open Set WP.V5.Stage1.SupportRelativeCandidate
open WP.External.ShortLoopStraighteningGeometry

variable {X : Type} [TopologicalSpace X] (U : Set X) {k : ℕ}
    (e : (Fin k × LoopCircle) ≃ₜ frontier U)
    (hA : ∀ p ∈ Uᶜ, ∃ i, closure (connectedComponentIn Uᶜ p) \
      connectedComponentIn Uᶜ p = indexedCircle e i)

/-- An actual representative point of the original outside component.
No new component, group, end or genus is selected. -/
def outsideRepresentative (c : ConnectedComponents {p : X // p ∉ U}) : {p : X // p ∉ U} :=
  (ConnectedComponents.surjective_coe c).choose

lemma outsideRepresentative_spec (c : ConnectedComponents {p : X // p ∉ U}) :
    ConnectedComponents.mk (outsideRepresentative U c) = c :=
  (ConnectedComponents.surjective_coe c).choose_spec

/-- Literal original outside connected-component set. -/
def outsideComponent (c : ConnectedComponents {p : X // p ∉ U}) : Set X :=
  connectedComponentIn Uᶜ (outsideRepresentative U c).val

lemma outsideComponent_mk (p : X) (hp : p ∉ U) :
    outsideComponent U (ConnectedComponents.mk ⟨p, hp⟩) = connectedComponentIn Uᶜ p := by
  unfold outsideComponent
  rw [connectedComponentIn_eq_image (outsideRepresentative U _).property,
    connectedComponentIn_eq_image hp]
  exact congrArg (fun A : Set {p : X // p ∉ U} => Subtype.val '' A)
    (ConnectedComponents.coe_eq_coe.mp (outsideRepresentative_spec U _))

/-- Unique actual attachment index for EVERY original outside component.
The prerequisite hA is proved from the adopted relative models in the actual
application; it is not added to an ambient source/classics record. -/
def componentAttachmentIndex (c : ConnectedComponents {p : X // p ∉ U}) : Fin k :=
  (hA (outsideRepresentative U c).val (outsideRepresentative U c).property).choose

lemma componentAttachmentIndex_spec (c : ConnectedComponents {p : X // p ∉ U}) :
    closure (outsideComponent U c) \ outsideComponent U c =
      indexedCircle e (componentAttachmentIndex U e hA c) :=
  (hA (outsideRepresentative U c).val (outsideRepresentative U c).property).choose_spec

/-- The index depends on the actual outside component only, and is the
unique circle whose WHOLE image is its actual closure-minus-component. -/
theorem componentAttachmentIndex_unique (c : ConnectedComponents {p : X // p ∉ U})
    (i : Fin k) (hi : closure (outsideComponent U c) \ outsideComponent U c = indexedCircle e i) :
    componentAttachmentIndex U e hA c = i :=
  indexedCircle_injective e ((componentAttachmentIndex_spec U e hA c).symm.trans hi)

end WP.V5.Stage1.RelativeIncidence
