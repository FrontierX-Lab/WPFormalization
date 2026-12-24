import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceUniformization
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalModuli

/-! A smooth algebraic curve has a genuine finite-area uniformization with three chosen ends. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.V5.Local.WPSource WP.Topology.StandardOrientable

variable {g n : ℕ} (hr : 2 < 2 * g + n) (C : StableMarkedCurveFamily G₀ g n)
    [Smooth C.prestable.projection]

theorem three_ends :
    ∃ (p : ℕ) (b : Fin 3 → Surface hr C)
      (r : MarkedRepresentation (actualWPPeripheral p 3 (show 2 < 2 * p + 3 by omega)) 0)
      (K : Surface hr C ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CompleteSurface (markedImage r)),
      singularEuler (Surface hr C) = (2 : ℤ) - 2 * p ∧
      Function.Injective b ∧ ∀ i, K (b i) = markedCentre r i := by
  let _ := connected hr C
  obtain ⟨p, ⟨V⟩, _⟩ := classified hr C
  obtain ⟨x⟩ := (inferInstance : Nonempty (Surface hr C))
  obtain ⟨_, _, _, e, _⟩ := Capping.disk_patch x
  let b (i : Fin 3) := (e.symm (i.val : ℂ)).val
  have hb : Function.Injective b := by
    intro i j h
    have he : (i.val : ℂ) = j.val := e.symm.injective (Subtype.ext h)
    exact Fin.ext (Nat.cast_injective he)
  have hp : 2 < 2 * p + 3 := by omega
  obtain ⟨r, K, hk⟩ := model_uniformization _ (actualWPPants p 3 hp) hp V b hb
  exact ⟨p, b, r, K, (model_iff hr C p).mp ⟨V⟩, hb, hk⟩

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
