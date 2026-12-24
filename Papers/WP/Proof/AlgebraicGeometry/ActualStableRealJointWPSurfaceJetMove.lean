import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceJet

/-! The differential is covariant under analytic disk changes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.AlgebraicGeometry.CurveGenus Deligne Deligne.Retained Deligne.Retained.Valuation

local notation "K₀" => Spec (CommRingCat.of ℂ)
namespace Surface
namespace Genus
open Vertical Deligne.Sections Deligne.Graph

variable {X : Scheme.{0}} [X.IsSeparated] {p : X ⟶ K₀}
  (D : Disk p) (A : ∀ q : X, ActualRelativeCanonicalModuleFrame p q) (q : X)


variable {D A q} {E : Disk p} {z w c : ℂ}

omit [X.IsSeparated] in
theorem same_read {U : X.Opens} (t : Γ(X, U)) (he : D.point z = E.point w) :
    D.readOn t z = E.readOn t w := by
  classical
  exact congrArg (fun x : Point X =>
    if h : ⊤ ≤ x ⁻¹ᵁ U then actualMarkedOpenEvaluation x U h t else 0) he

theorem Scale.move (h : Scale E A q w c)
    (hz : z ∈ ball 0 D.r) (hw : w ∈ ball 0 E.r) (he : D.point z = E.point w)
    (hu : ⊤ ≤ E.point w ⁻¹ᵁ (A q).originalOpen) :
    Scale D A q z (c * deriv (D.transfer E) z) := by
  have hx : z ∈ D.overlap E := ⟨hz, w, hw, he⟩
  have ht := D.transfer_eq E hz hw he
  intro t
  have hl : D.readOn t =ᶠ[𝓝 z] E.readOn t ∘ D.transfer E := by
    filter_upwards [(D.overlap_open E).eventually_mem hx] with y hy
    exact same_read _ (D.moves E hy).2
  have hd : DifferentiableAt ℂ (E.readOn t) (D.transfer E z) := by
    rw [ht]
    exact (E.analytic_readOn t (ball_subset_closedBall hw) hu).differentiableAt
  rw [hl.deriv_eq, deriv_comp z hd (D.transfer_analytic E hx).differentiableAt,
    ht, h t, same_read _ he, mul_assoc]

end Genus
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
