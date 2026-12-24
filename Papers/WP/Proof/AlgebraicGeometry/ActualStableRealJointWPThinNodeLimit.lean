import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinNodeSingular

/-! Coordinate evaluations on the node preserve point limits and analytic disk germs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology

open WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet

open Smoothing Forget.Fibre.Jet Polynomial PencilSlice


attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp
  PointedPrestableFamily.flat ActualRelativeStandardNodeChart.coeffRing
  ActualRelativeStandardNodeChart.vEtale ActualRelativeStandardNodeChart.nEtale

local notation "o" => IsLocalRing.closedPoint ℂ

variable {S Z W : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)
local notation "p" => F.prestable.projection

variable {R : Type} [CommRing R] {I : Type} {L : Filter I}

theorem here {x : Point Z} {Q : Point Z → Prop} (h : ∀ᶠ u in around x, Q u) : Q x := by
  have he : Tendsto (fun _ : Unit => x) (𝓝 ()) (around x) :=
    tendsto_around.mpr fun _ => tendsto_const_nhds
  exact (he.eventually h).self_of_nhds

theorem value_tendsto {a : I → Point (Spec (CommRingCat.of R))}
    {x : Point (Spec (CommRingCat.of R))} (h : PointLimit a L x) (r : R) :
    Tendsto (fun i => pull (a i) r) L (𝓝 (pull x r)) := by
  have h' : (fun i => pull (a i) r) = fun i =>
      complexPointEval (a i) ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) :=
    funext fun i => Smoothing.element (a i) r
  rw [h',Smoothing.element x r]
  exact h ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)

theorem value_analytic {a : ℂ → Point (Spec (CommRingCat.of R))} {z : ℂ}
    (h : AnalyticPoints a z) (r : R) : AnalyticAt ℂ (fun i => pull (a i) r) z := by
  have h' : (fun i => pull (a i) r) = fun i =>
      complexPointEval (a i) ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) :=
    funext fun i => Smoothing.element (a i) r
  rw [h']
  exact h.self_of_nhds ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)

theorem point_ext (a : R) {x y : Point (Spec (CommRingCat.of (NodeTensor.CoordinateRing R a)))}
    (hr : x ≫ relativeAffineNodeProjection a = y ≫ relativeAffineNodeProjection a)
    (hx : pull x (first a) = pull y (first a)) (hy : pull x (second a) = pull y (second a)) :
    x = y := by
  apply Spec.preimage_injective
  apply CommRingCat.hom_ext
  refine same_node a ?_ hx hy
  have h := congrArg Spec.preimage hr
  rw [Spec.preimage_comp,Spec.preimage_comp,relativeAffineNodeProjection,Spec.preimage_map] at h
  exact congrArg CommRingCat.Hom.hom h

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet
