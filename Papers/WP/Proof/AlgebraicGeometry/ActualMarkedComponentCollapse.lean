import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkGeometricSmoothImage

/-! The point relation of an actual contraction of a single marked component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y X' Y' : Scheme.{0}}

/-- All points of one irreducible component through the mark have the same
image, and every point outside that component is alone in its fibre. -/
def ActualMarkedComponentCollapse (c : X ⟶ Y) (x : X) : Prop :=
  ∃ Z : IrreducibleComponent X, x ∈ Z.val ∧
    ∀ a b : X, c a = c b ↔ a = b ∨ a ∈ Z.val ∧ b ∈ Z.val

/-- Change both presentations by isomorphisms, preserving the actual point relation. -/
theorem ActualMarkedComponentCollapse.transport
    {c : X ⟶ Y} {x : X} (hc : ActualMarkedComponentCollapse c x)
    (u : X ⟶ X') [IsIso u] (v : Y ⟶ Y') [IsIso v]
    (d : X' ⟶ Y') (he : c ≫ v = u ≫ d) :
    ActualMarkedComponentCollapse d (u x) := by
  obtain ⟨Z, hx, hZ⟩ := hc
  have hI : u '' Z.val ∈ irreducibleComponents X' := by
    refine ⟨Z.property.1.image u u.continuous.continuousOn, ?_⟩
    intro U hi hs
    let f := u.homeomorph.symm
    have hsub : Z.val ⊆ f '' U := fun z hz =>
      ⟨u z, hs ⟨z, hz, rfl⟩, u.homeomorph.symm_apply_apply z⟩
    have hr := Z.property.2 (hi.image f f.continuous.continuousOn) hsub
    intro z hz
    exact ⟨f z, hr ⟨z, hz, rfl⟩, u.homeomorph.apply_symm_apply z⟩
  refine ⟨⟨_, hI⟩, ⟨x, hx, rfl⟩, ?_⟩
  intro a b
  obtain ⟨a, rfl⟩ := u.surjective a
  obtain ⟨b, rfl⟩ := u.surjective b
  have h (w : X) : d (u w) = v (c w) := congrArg (fun f : X ⟶ Y' => f w) he.symm
  change d (u a) = d (u b) ↔ u a = u b ∨ u a ∈ u '' Z.val ∧ u b ∈ u '' Z.val
  have hu : Function.Injective u := u.homeomorph.injective
  have hv : Function.Injective v := v.homeomorph.injective
  have hi (w : X) : u w ∈ u '' Z.val ↔ w ∈ Z.val := by
    constructor
    · rintro ⟨z, hz, he'⟩
      exact hu he' ▸ hz
    · exact fun hw => ⟨w, hw, rfl⟩
  rw [h, h, hv.eq_iff, hZ, hu.eq_iff, hi, hi]

end WP.AlgebraicGeometry.MarkedCurves
