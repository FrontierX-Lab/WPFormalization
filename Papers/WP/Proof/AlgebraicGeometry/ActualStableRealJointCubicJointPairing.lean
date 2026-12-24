import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointUniform
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointChart

/-! Two local representatives of the relabelled pointed family give the same physical pairing. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource
open Physical Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open Drop Drop.Extension Drop.Genus Pieces.Moving
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal Physical.Surgery
open Physical.Boundary

namespace Drop.Genus

variable {g n : ℕ} {h : 2 < 2 * g + n}
local notation "d₀" => WP.dimension g n
local notation "V" => RealModel d₀
local notation "J₀" => SmoothCurves.rotation d₀
variable {i : Index (families h)} {x : RealModel (WP.dimension g n)}

open Surface Forget.Fibre Forget.Fibre.System Relative
local notation "Pₙ" => actualWPPeripheral g n h
local notation "Mₙ" => actualGeometricMarkingGroup (Pₙ)
local notation "Cₙ" => actualBorderedInversePrecompositionAction (Pₙ) 0 (Mₙ)
local notation "Dₙ" => actualWPPants g n h
local notation "Fₙ" => actualWPStableFN g n h 0 (fun _ => le_rfl)
local notation "Raw" => BorderedWP.MarkedRepresentation (Pₙ) 0

open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open Reflection Filling.Developing.Mirror

open WP.Geometry.Prestable

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {τ : Equiv.Perm (Fin n)}
local notation "Yₙ" i:max z:max => Pieces.curve (domains h) i (complexify d₀ z)

set_option maxHeartbeats 1600000 in
-- Use the same cut after reindexing the holonomy and changing the complex chart.
theorem joint_pairing (hn : 0 < n) {j : Fin d₀} (R : Cut (Dₙ) j)
    (hp : ∀ b ∈ ends R, ForwardEnd (Pₙ) b) (hl : (ends R).length = n)
    {i' : Index (families h)} {φ : V → V} (hφ : ContDiffAt ℝ 1 φ x)
    (ha : ∀ᶠ z in 𝓝 x, Nonempty (relabelStableFamily (Yₙ i z) τ ⟶
      Pieces.curve (domains h) i' (complexify d₀ (φ z))))
    {u v : V → Raw} (hu : Regular u x) (hv : Regular v (φ x))
    (h₁ : ∀ᶠ z in 𝓝 x, ∃ _ : Smooth (Yₙ i z).prestable.projection,
      UniformizedBy h (Yₙ i z) (u z))
    (h₂ : ∀ᶠ z in 𝓝 (φ x), ∃ _ : Smooth (Yₙ i' z).prestable.projection,
      UniformizedBy h (Yₙ i' z) (v z)) (a b : V) :
    surfaceFunctional hu R (fun d hd => (hp d hd).peripheral) b a =
      surfaceFunctional hv R (fun d hd => (hp d hd).peripheral)
        (fderiv ℝ φ x b) (fderiv ℝ φ x a) := by
  let _ := actual_marking_countable h
  obtain ⟨s⟩ := nonempty_peripheralRelabelling (Pₙ) τ
  have hu' := regular_relabel s hu
  have he : ∀ᶠ z in 𝓝 x, forgetMarking (Pₙ) 0 (toMarkedClass ((s.move (Pₙ) 0 ∘ u) z)) =
      forgetMarking (Pₙ) 0 (toMarkedClass ((v ∘ φ) z)) := by
    filter_upwards [ha,h₁,hφ.continuousAt.eventually h₂] with z hz hU hV
    obtain ⟨_,hf⟩ := hU
    obtain ⟨_,hg⟩ := hV
    exact joint_moduli s hz.some hf hg
  rw [← surface_change hn R hp hl hφ hv]
  exact (surface_relabel s hn (joint_forward s) hu R hp hl R hp hl a b).symm.trans
    (surface_quotient (Fₙ) (Cₙ) hn (actualWPPeripheral_positive _ _ _) R hp hl
      hu' (hv.comp hφ rfl) he a b)

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
