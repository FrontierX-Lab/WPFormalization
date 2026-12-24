import Papers.WP.Proof.Topology.StandardOrientableGenus
import Papers.WP.Proof.External.PantsFamilyUniqueness

/-! The literal standard03 surface with ONLY one specified boundary component
retained. This is a concrete space, not a genus/cusp metadata substitute. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.NativePantsBoundaryProof
open Set WP.Topology WP.External.PantsCluster

abbrev StandardPants := StandardOrientable.model 0 3
abbrev StandardPantsBoundary := StandardOrientable.boundary 0 3
abbrev StandardPantsBoundaryComponent := ConnectedComponents StandardPantsBoundary

def retainedPantsSet (physical : StandardPantsBoundaryComponent) : Set StandardPants :=
  {x | ∀ hx : x ∈ StandardPantsBoundary,
    ConnectedComponents.mk (⟨x,hx⟩ : StandardPantsBoundary)=physical}

abbrev RetainedPants (physical : StandardPantsBoundaryComponent) := retainedPantsSet physical

/-- Precise remaining concrete topology TARGET only; no inhabitant or ordinary
input is supplied. The actual physical boundary must map to the unit circle. -/
def RetainedPantsBoundaryChart (physical : StandardPantsBoundaryComponent) : Prop :=
  ∃ e : RetainedPants physical ≃ₜ TwicePuncturedDisk,
    ∀ p, p.val ∈ StandardPantsBoundary ↔ ‖(e p).val‖=1

def StandardPantsBoundaryChartTarget : Prop :=
  ∀ physical : StandardPantsBoundaryComponent, RetainedPantsBoundaryChart physical

/-- A genuine complete component labelling proves EXACTLY which standard
points remain; one physical component is kept and all cusp components removed. -/
theorem deleted_complement_eq_retained {A D : Type} [Subsingleton A]
    (a : A) (Z : Set StandardPants) (hZ : Z ⊆ StandardPantsBoundary)
    (L : StandardPantsBoundaryComponent ≃ A ⊕ D)
    (hlabel : ∀ x : StandardPantsBoundary,
      x.val ∈ Z ↔ ∃ d : D, L (ConnectedComponents.mk x)=Sum.inr d) :
    Zᶜ=retainedPantsSet (L.symm (Sum.inl a)) := by
  ext x
  constructor
  · intro hx hboundary
    apply L.injective
    rw [L.apply_symm_apply]
    cases he : L (ConnectedComponents.mk (⟨x,hboundary⟩ : StandardPantsBoundary)) with
    | inl b => exact congrArg Sum.inl (Subsingleton.elim b a)
    | inr d => exact (hx ((hlabel ⟨x,hboundary⟩).mpr ⟨d,he⟩)).elim
  · intro hx hxZ
    have he := hx (hZ hxZ)
    obtain ⟨d,hd⟩ := (hlabel ⟨x,hZ hxZ⟩).mp hxZ
    have hf := congrArg L he
    rw [L.apply_symm_apply,hd] at hf
    cases hf

end WP.V5.Spectral.NativePantsBoundaryProof
