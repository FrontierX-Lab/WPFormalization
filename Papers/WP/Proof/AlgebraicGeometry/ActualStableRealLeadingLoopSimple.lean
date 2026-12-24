import Papers.WP.Proof.Geometry.HyperbolicSimpleGeodesic
import Papers.WP.Proof.Geometry.HyperbolicDisjointAxisClasses
import Papers.WP.Proof.Geometry.HyperbolicFreeConjugacy
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedTransportedAxes
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.DeckParabolicCharacterization
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingStockRecursion

/-! Straighten simple boundary walks in the physical marked surface. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.V5.GenuineChildCut WP.V5.CutComponentFamily WP.V5.Local.CutTree
open WP WP.External WP.External.HyperbolicPacking WP.V5.Stage1.DisjointCarriers
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.Local.MarkedReference
open WP.V5.Local.CuspLabels WP.V5.ReindexedCut WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.CoherentLift WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut MarkedCut GlobalFactory
open ConvexDomain PhysicalCuspLabels
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Geometry.HyperbolicGaussBonnet
open WP.Topology.StandardOrientable

open WP.Geometry.HyperbolicGaps.Normal.BasedPair

open WP.V5.Local.CutNielsen WP.V5.Local.BasedCarrier WP.V5.Local.Statements
namespace Trinion.Walk

open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.FreeLoops
open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.WeilPetersson
open WP.Geometry.HyperbolicModel.Axial.Classification WP.V5.Local.WordMinimum
open scoped unitInterval


local notation "surf" Δ:max => WP.Geometry.HyperbolicModel.OrbitSurface Δ

variable {Δ : Subgroup SL(2, ℝ)} {γ δ : Δ}

structure Loop (Δ : Subgroup SL(2, ℝ)) (γ : Δ) where
  path : C(unitInterval,ℍ)
  closes : path 1 = (γ : SL(2, ℝ)) • path 0
  simple : (SubgroupLoops.projectedLoop Δ path γ closes).Simple

namespace Loop

variable (u : Loop Δ γ) (v : Loop Δ δ)

def curve := SubgroupLoops.projectedLoop Δ u.path γ u.closes
def trace := u.curve.trace

variable [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (h : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
  (k : 2 < |Matrix.trace (δ : SL(2, ℝ)).val|)

include u in
theorem primitive (d : Δ) (m : ℕ) (hm : 2 ≤ m)
    (h : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) : d ^ m ≠ γ :=
  primitive_of_simple_hyperbolic_lift Δ u.curve u.simple u.path (fun _ => rfl)
    γ u.closes h d m hm

include u in
theorem injective :
    InjOn (OrbitSurface.projection Δ ∘ hyperbolicAxis γ h) (Ico 0 (translationLength γ)) :=
  simple_hyperbolicAxis_injOn Δ u.curve u.simple u.path (fun _ => rfl) γ u.closes h

theorem disjoint (hd : Disjoint u.trace v.trace)
    (hne : ¬ ∃ d : Δ, δ = d*γ*d⁻¹ ∨ δ = d*γ⁻¹*d⁻¹) :
    Disjoint (OrbitSurface.projection Δ '' range (hyperbolicAxis γ h))
      (OrbitSurface.projection Δ '' range (hyperbolicAxis δ k)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨_,⟨s,rfl⟩,rfl⟩ ⟨_,⟨t,rfl⟩,ht⟩
  obtain ⟨d,he⟩ := (OrbitSurface.projection_eq_iff Δ _ _).mp ht
  exact hne (conjugateOrInverse_of_disjoint_straight_axes_meet Δ u.curve v.curve
    u.simple v.simple u.path v.path (fun _ => rfl) (fun _ => rfl)
    γ δ u.closes v.closes h k hd d s t he.symm)

end Loop

end Trinion.Walk
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
