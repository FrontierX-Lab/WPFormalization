import Papers.WP.Proof.AlgebraicGeometry.ActualGeometricStabilizerIdentityBaseChange

/-! A proper map preserving all sections is invertible near any finite fibre. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace WP.AlgebraicGeometry

/-- Finiteness is needed only over the chosen point, even for a nonreduced target. -/
theorem actualProperSheafQuotient_isIso_near_finiteFibre {X Y : Scheme.{0}}
    (f : X ⟶ Y) [IsProper f] (hApp : ∀ U : Y.Opens, IsIso (f.app U))
    (y : Y) (hy : (f ⁻¹' {y}).Finite) :
    ∃ V : Y.Opens, y ∈ V ∧ IsIso (f ∣_ V) := by
  obtain ⟨V, hV, hfin⟩ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton f y hy
  refine ⟨V, hV, ?_⟩
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := .isomorphisms Scheme)
  intro z
  obtain ⟨U, hU, hz, _⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top z)
  refine ⟨U, hz, (isIso_morphismRestrict_iff_isIso_app (f ∣_ V) hU).mpr ?_⟩
  rw [morphismRestrict_app]
  let _ : IsIso (f.app (V.ι ''ᵁ U)) := hApp _
  infer_instance

end WP.AlgebraicGeometry
