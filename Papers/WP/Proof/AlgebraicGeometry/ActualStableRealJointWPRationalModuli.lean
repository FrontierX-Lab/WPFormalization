import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingFilling
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalRealization

/-! The original identification of marked curves and WP points in every stable genus-zero type. -/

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
open WP.V5.Local.WPSource

variable {n : ℕ} (hr : 2 < 2 * 0 + n)
local notation "P₁" => actualWPPeripheral 0 n hr

theorem genusZero_uniformizes : UniformizesCurves hr := by
  intro Y hY
  obtain ⟨E, hE⟩ := matched hr Y _ P₁ (actualWPPants 0 n hr)
  obtain ⟨ρ, F, he, ho, hf, hu⟩ := marking P₁ (by omega) E (fun i => (hE i).2.1)
  have h := marked_ends P₁ F hu
  let r : MarkedRepresentation P₁ 0 :=
    ⟨ρ, (actual_zero_mixedAdmissible_iff P₁ ρ).mpr (admissible P₁ ρ F he ho h)⟩
  obtain ⟨K, hK⟩ := analytic_filling r E F he h hf
  refine ⟨r, K, fun i => ?_⟩
  rw [← (hE i).1, hK]

def genusZero_moduli : Physical.Identification 0
    (actualBorderedInversePrecompositionAction P₁ 0 (actualGeometricMarkingGroup P₁)) :=
  genusZero_identification hr (genusZero_uniformizes hr)

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
