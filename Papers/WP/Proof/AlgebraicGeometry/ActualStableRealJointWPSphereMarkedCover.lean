import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMarkedHarmonic
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAnnulusCommon
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAnnulusCovering

/-! A common upper half-plane for the two covering projections. -/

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
local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)
local notation "V" => RealModel (WP.dimension 0 4)
local notation "c₀" => complexify (WP.dimension 0 4)
variable (i : Index (families h₄))
local notation "Y₀" u:max => Pieces.curve (domains h₄) i (c₀ u)


local notation "R₄" => actualWPReference 0 4 h₄
local notation "P₄" => actualWPPeripheral 0 4 h₄
local notation "Raw" => MarkedRepresentation P₄ 0
local notation "SL₂" => SL(2, ℝ)

open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
local notation "F₄" => actualWPStableFN 0 4 h₄ 0 (fun _ => le_rfl)
local notation "X₄" => MarkedClass P₄ 0
local notation "C₄" => actualBorderedInversePrecompositionAction P₄ 0
  (actualGeometricMarkingGroup P₄)

open SmoothCurves Leading.Fixed Leading.Fixed.Full
local notation "D₄" => actualWPPants 0 4 h₄
local notation "e₄" => horizontal 1
local notation "r₄" => SmoothCurves.rotation 1 (horizontal 1)



open MeasureTheory
local notation "Fᵢ" => intrinsicFN (F₄)
local notation "Y" => Model (WP.dimension 0 4)
local notation "Cₛ" => CompleteSurface (Subtype.val (R₄))
local notation "π₀" => referenceProjection (R₄)
local notation "U₄" => StableMarkedCurveFamily G₀ 0 4

theorem plane_coverings {M : Type} [TopologicalSpace M] {p q : ℍ → M}
    (hp : IsCoveringMap p) (hq : IsCoveringMap q) (hs : Function.Surjective q) :
    ∃ H : ℍ ≃ₜ ℍ, ∀ z, p z = q (H z) := by
  let b := UpperHalfPlane.I
  obtain ⟨w, hw⟩ := hs (p b)
  obtain ⟨F, ⟨hf, he⟩, _⟩ := hq.existsUnique_continuousMap_lifts ⟨p, hp.continuous⟩ b w hw
  obtain ⟨G, ⟨hg, hd⟩, _⟩ := hp.existsUnique_continuousMap_lifts ⟨q, hq.continuous⟩ w b hw.symm
  have hl : G ∘ F = id := by
    refine hp.eq_of_comp_eq (G.continuous.comp F.continuous) continuous_id ?_ b ?_
    · funext z
      exact (congrFun hd (F z)).trans (congrFun he z)
    · exact (congrArg G hf).trans hg
  have hr : F ∘ G = id := by
    refine hq.eq_of_comp_eq (F.continuous.comp G.continuous) continuous_id ?_ w ?_
    · funext z
      exact (congrFun he (G z)).trans (congrFun hd z)
    · exact (congrArg F hg).trans hf
  exact ⟨⟨⟨F, G, congrFun hl, congrFun hr⟩, F.continuous, G.continuous⟩,
    fun z => (congrFun he z).symm⟩

theorem plane_range {M : Type} [TopologicalSpace M] {p : ℍ → M}
    {N : Type} [TopologicalSpace N] (q : ℍ → N) (r : N → M)
    (hp : IsCoveringMap (rangeFactorization p)) (hq : IsCoveringMap q)
    (hs : Function.Surjective q) (hr : Topology.IsEmbedding r) (h : range r = range p) :
    ∃ H : ℍ ≃ₜ ℍ, ∀ z, p z = r (q (H z)) := by
  let K := hr.toHomeomorph.trans (Homeomorph.setCongr h)
  obtain ⟨H, he⟩ := plane_coverings hp (hq.homeomorph_comp K) (K.surjective.comp hs)
  exact ⟨H, fun z => congrArg Subtype.val (he z)⟩

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
