import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableIsolated

/-! Transport an open FN image around a uniformizing family to every representative of its orbit. -/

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

theorem realizable_interior (F : ClassicalFNCoordinates (Dₙ) 0)
    (x : V) (u : V → Raw) (hu : ∀ᶠ z in 𝓝 x, Realizable h (u z))
    (ho : Filter.map (oriented_coords F ∘ toMarkedClass ∘ u) (𝓝 x) =
      𝓝 (oriented_coords F (toMarkedClass (u x))))
    (r : Raw) (he : toModuli r = toModuli (u x)) :
    {s | Realizable h s} ∈ 𝓝 r := by
  let A := oriented_coords F
  let T := {z | Realizable h (u z)}
  have hm : (A ∘ toMarkedClass ∘ u) '' T ∈ 𝓝 (A (toMarkedClass (u x))) := by
    rw [← ho]
    exact image_mem_map hu
  obtain ⟨b,hb⟩ := ((Cₙ).orbit_fibres (toMarkedClass r) (toMarkedClass (u x))).mp he
  let G := BorderedWP.move (Pₙ) 0 (Cₙ) b
  have hq : Continuous (toMarkedClass : Raw → MarkedClass (Pₙ) 0) :=
    continuous_quot_mk
  have hc : Continuous (A ∘ G ∘ toMarkedClass) :=
    (oriented_continuous F).comp (((Cₙ).continuous b).comp hq)
  have ht : Tendsto (A ∘ G ∘ toMarkedClass) (𝓝 r) (𝓝 (A (toMarkedClass (u x)))) := by
    rw [← hb]
    exact hc.continuousAt
  filter_upwards [ht.eventually hm] with s hs
  obtain ⟨z,hz,hzs⟩ := hs
  apply Realizable.change h hz
  apply ((Cₙ).orbit_fibres (toMarkedClass s) (toMarkedClass (u z))).mpr _ |>.symm
  exact ⟨b,(oriented_injective F hzs).symm⟩

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
