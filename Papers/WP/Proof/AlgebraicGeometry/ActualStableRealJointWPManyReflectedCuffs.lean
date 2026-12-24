import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPManyProjection
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanCentredPullback

/-! Reflect the uniformizing chart to read the signed cuff pairing on the marked sphere. -/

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

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicBoundary
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open scoped UpperHalfPlane MatrixGroups
open IsManifold Set
namespace Sphere

local notation "𝔻₀" => Metric.ball (0 : ℂ) 1

open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.Geometry.Cohomology Physical Pieces
open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open Physical.Holonomy.Goldman.Periods.Filling.Developing.Mirror
open SmoothCurves
namespace Many

variable {n : ℕ} (h : 2 < 2 * 0 + n)
local notation "Rₙ" => actualWPReference 0 n h
local notation "Pₙ" => actualWPPeripheral 0 n h
local notation "Raw" => MarkedRepresentation (Pₙ) 0
local notation "Word" => Deck (Subtype.val (Rₙ))
local notation "Cₙ" => actualBorderedInversePrecompositionAction (Pₙ) 0
  (actualGeometricMarkingGroup (Pₙ))
local notation "Dₙ" => actualWPPants 0 n h
local notation "Fₙ" => actualWPStableFN 0 n h 0 (fun _ => le_rfl)

open Physical.Holonomy.Goldman.Periods.Reflection
open WP.External.TopPairing WP.External

local notation "dₙ" => WP.dimension 0 n
local notation "V" => RealModel (WP.dimension 0 n)
local notation "Iₙ" => Index (families h)
local notation "Yₙ" i:max z:max => Pieces.curve (domains h) i (complexify (WP.dimension 0 n) z)
local notation "Jₙ" => Physical.Identification 0 (Cₙ)

variable (e : MulAut (Deck (actualWPReference 0 n h).val))
  (κ : MarkedRepresentation (actualWPPeripheral 0 n h) 0 →
    MarkedRepresentation (actualWPPeripheral 0 n h) 0)
  (hκ : ∀ (r : MarkedRepresentation (actualWPPeripheral 0 n h) 0) b,
    (κ r).val.hom b = reflectingPSL (r.val.hom (e b)))
  (he : CuffReversal (actualWPPants 0 n h) e)
  (hg : ∀ i, IsConj ((actualWPPeripheral 0 n h).generator i)⁻¹
    (e ((actualWPPeripheral 0 n h).generator i)))
  (hn : 0 < n) (R : ∀ i, Cut (actualWPPants 0 n h) i)
  (hp : ∀ i, ∀ b ∈ ends (R i), ForwardEnd (actualWPPeripheral 0 n h) b)
  (hc : ∀ i, (ends (R i)).length = n)

local notation "Sₙ" => mid_section (intrinsicFN (Fₙ)) e κ hκ
local notation "Φ" => centredFN (intrinsicFN (Fₙ)) e κ hκ

include he hg hn hp hc in
theorem reflected_cuffs (j : Fin dₙ) (α : Iₙ → V → Alt dₙ 2) :
    (∀ i, ∀ x ∈ smoothOpen h i, ∃ (f : V → Raw) (hf : Regular f x),
      (∀ᶠ z in 𝓝 x, ∃ _ : Smooth (Yₙ i z).prestable.projection, UniformizedBy h (Yₙ i z) (f z)) ∧
      ∀ v w, α i x ![v, w] =
        -surfaceFunctional hf (R j) (fun a ha => (hp j a ha).peripheral) w v) →
      ∃ J : Jₙ, CuffPullback (hr := h) (sectionFN (Fₙ) (Sₙ)) J α := by
  intro hread
  let _ := actual_marking_countable h
  obtain ⟨d,σ,J,_,hd,hσ,hJ⟩ := reflected_projection h
  refine ⟨J, centred_pullback (Fₙ) (Cₙ) e κ hκ he hg hn R hp hc j J α ?_⟩
  intro i x hx
  obtain ⟨f,hf,ht,hm⟩ := hread i x hx
  let r := σ ∘ f
  have H (z : V) (a) : (r z).val.hom a = reflectingPSL ((f z).val.hom (d a)) := hσ _ a
  refine ⟨r, mirror_regular (g := 0) (n := n) (u := f) (u' := r) d H hf, ?_, ?_⟩
  · filter_upwards [ht] with y hy
    obtain ⟨hs, hu⟩ := hy
    exact ⟨hs, hJ _ hs (f y) hu⟩
  intro v w
  exact (hm v w).trans
    (marked_mirror hn (Fₙ) (actualWPPeripheral_positive _ _ _) d hd
      (r := f) (s := r) H hf (R j) _ v w).symm

end Many
end Sphere
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
