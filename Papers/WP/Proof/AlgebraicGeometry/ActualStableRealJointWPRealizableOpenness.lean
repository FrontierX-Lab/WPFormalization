import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizeMaps
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPOpenMapping

/-! Openness of the actual algebraic locus from one-sided Jacobian sign and isolated fibres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Surface

open Physical Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ}
local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)

open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
variable (h : 2 < 2 * g + n)
local notation "Pₙ" => actualWPPeripheral g n h
local notation "Cₙ" => actualBorderedInversePrecompositionAction (Pₙ) 0
  (actualGeometricMarkingGroup (Pₙ))
local notation "Dₙ" => actualWPPants g n h
local notation "Fₙ" => actualWPStableFN g n h 0 (fun _ => le_rfl)
local notation "Iₙ" => Index (families h)
local notation "Raw" => BorderedWP.MarkedRepresentation (Pₙ) 0
local notation "Yₙ" i:max z:max => Pieces.curve (domains h) i (complexify (WP.dimension g n) z)

theorem isOpen_realizable
    (j : Fin d₀) (R : Cut (Dₙ) j) (hp : ∀ a ∈ ends R, ForwardEnd (Pₙ) a)
    (hl : (ends R).length = n) (α : Iₙ → V → Alt d₀ 2)
    (hread : ∀ i, ∀ x ∈ smoothOpen h i, ∃ (f : V → Raw) (hf : Regular f x),
      (∀ᶠ z in 𝓝 x, ∃ _ : Smooth (Yₙ i z).prestable.projection,
        UniformizedBy h (Yₙ i z) (f z)) ∧
      ∀ v w, α i x ![v, w] =
        -surfaceFunctional hf R (fun a ha => (hp a ha).peripheral) w v)
    (hα : ∀ i, ∀ x ∈ smoothOpen h i, 0 ≤ liouville (α i x)) :
    IsOpen {r | Realizable h r} :=
  isOpen_realizable_of_local h open_mapping (Comparison.algebraic_maps h) j R hp hl α hread hα

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
