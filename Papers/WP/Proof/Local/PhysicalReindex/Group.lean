import Papers.WP.Proof.Local.SupportEvent.OneCoset
import Papers.WP.Proof.Local.PhysicalCosets.Unique

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped Classical
namespace WP.V5.Local.PhysicalReindex
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.TupleAnnular WP.V5.Local.CosetUnfolding WP.V5.Local.FixedTuple

/-- Literal inverse-conjugate tuple membership is equivalent to carrying
its WHOLE generated subgroup in the actual conjugated subgroup. -/
theorem tuple_membership_iff_generated_conjugate (Gamma : SurfaceGroup)
    (H : Subgroup (Deck Gamma)) {j : ℕ} (a : Fin j → PSL2) (g : Deck Gamma) :
    (∀ i, (g : PSL2)⁻¹*a i*(g : PSL2) ∈ subgroupPSL Gamma H) ↔
      tupleGeneratedGroup a ≤ (H.map (MulAut.conj g).toMonoidHom).map Gamma.val.group.subtype := by
  have hmem (b : PSL2) : b ∈ (H.map (MulAut.conj g).toMonoidHom).map Gamma.val.group.subtype ↔
      (g : PSL2)⁻¹*b*(g : PSL2) ∈ subgroupPSL Gamma H := by
    constructor
    · rintro ⟨c,⟨d,hd,rfl⟩,rfl⟩
      change (g : PSL2)⁻¹*((g : PSL2)*(d : PSL2)*(g : PSL2)⁻¹)*(g : PSL2) ∈ subgroupPSL Gamma H
      have he : (g : PSL2)⁻¹*((g : PSL2)*(d : PSL2)*(g : PSL2)⁻¹)*(g : PSL2)=(d : PSL2) := by group
      rw [he]
      exact ⟨d,hd,rfl⟩
    · rintro ⟨d,hd,he⟩
      refine ⟨g*d*g⁻¹,⟨d,hd,rfl⟩,?_⟩
      change (g : PSL2)*(d : PSL2)*(g : PSL2)⁻¹=b
      change (d : PSL2)=(g : PSL2)⁻¹*b*(g : PSL2) at he
      rw [he]
      group
  constructor
  · intro ha
    apply tupleGeneratedGroup_le
    intro i
    exact (hmem _).mpr (ha i)
  · intro ha i
    exact (hmem _).mp (ha (tuple_atom_mem a i))

end WP.V5.Local.PhysicalReindex
