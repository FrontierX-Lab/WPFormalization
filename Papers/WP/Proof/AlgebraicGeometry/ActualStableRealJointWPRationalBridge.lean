import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalUniformization
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalPlane

/-! Actual capped genus-zero quotients are analytically isomorphic to rational curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre WP.Geometry.Prestable
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface


open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open Physical.Holonomy.Goldman.Periods.Filling

variable {m n : ℕ} {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n}
    (D : ReferencePants R P 0) (ρ : BorderedWP.MarkedRepresentation P 0)
    (hr : 2 < 2 * 0 + m) (C : StableMarkedCurveFamily G₀ 0 m)
    [Smooth C.prestable.projection]

include D in
theorem genusZero_equivalence (hn : 0 < n) (p : CompleteSurface (BorderedWP.markedImage ρ)) :
    ∃ E : Surface hr C ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CompleteSurface (BorderedWP.markedImage ρ),
      E (Sphere.loc hr C true 0) = p := by
  let _ := complete_compact ρ
  obtain ⟨e⟩ := punctured_uniformization p (punctured_plane D ρ hn p)
  obtain ⟨E, he, _⟩ := puncture_extension (Sphere.loc hr C true 0) p
    ((Sphere.plane hr C).trans e.symm)
  exact ⟨E, he⟩

end Surface

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
